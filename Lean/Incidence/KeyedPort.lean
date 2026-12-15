import Keyed

/- Compare two boundary tests without assuming that all objects have
   the same type, or that different witnesses have distinct keys. -/
namespace KeyedPort
open DeltaFamily Keyed
variable {A I K W : Type} {G : Graph A I K W} {B : SetOf A} {N : SetOf W}

/-- B marks persistent objects and N marks newly enabled witnesses.
    Old rules have only persistent dependencies. -/
structure Edit (G : Graph A I K W) (B : SetOf A) (N : SetOf W) : Prop where
  closed : ∀ a i k w, B a → G.rule a i k w → ¬N w → sub (G.dep w) B
  fresh : ∀ a i k w, ¬B a → G.rule a i k w → N w

def before (G : Graph A I K W) (B : SetOf A) (N : SetOf W) : Graph A I K W :=
  { G with obj := fun a => G.obj a ∧ B a
           rule := fun a i k w => G.rule a i k w ∧ ¬N w }

def free (G : Graph A I K W) (B : SetOf A) := exterior G B B

/-- Include both old recipients and old prerequisites of usable fresh rules. -/
def port (G : Graph A I K W) (B : SetOf A) (N : SetOf W) (x : A) :=
  B x ∧ ∃ a i k w, G.obj a ∧ G.asks a i ∧ G.rule a i k w ∧ N w ∧ sub (G.dep w) (free G B) ∧
    (a = x ∨ G.dep w x)

def gain (G : Graph A I K W) (B : SetOf A) (N : SetOf W) :=
  ∃ x, B x ∧ live G x ∧ ¬live (before G B N) x

theorem upper : sub (live G) (free G B) :=
  fun _ h => ⟨_,fun _ u => ⟨id,fun _ => greatest _ u⟩,h⟩

theorem persist : sub (live (before G B N)) (live G) := by
  rintro x ⟨S,h,m⟩
  refine ⟨S,fun a u => ⟨(h a u).1.1,fun i j => BlockTools.mono ?_ ((h a u).2 i j)⟩,m⟩
  rintro k ⟨w,⟨g,_⟩,d⟩
  exact ⟨w,g,d⟩

variable (e : Edit G B N)
include e

theorem direct : gain G B N ↔
    ∃ x, port G B N x ∧ live G x ∧ ¬live (before G B N) x := by
  refine ⟨?_,fun ⟨x,p,l,n⟩ => ⟨x,p.1,l,n⟩⟩
  rintro ⟨x,b,l,n⟩
  apply Classical.byContradiction
  intro no
  let O := live (before G B N)
  let S := fun a => B a ∧ live G a
  have o : sub O S := fun _ h => ⟨(greatest _ h).1.2,persist _ h⟩
  apply n
  refine ⟨S,?_,b,l⟩
  rintro a ⟨u,h⟩
  by_cases y : O a
  · exact mono _ o _ (greatest _ y)
  refine ⟨⟨(greatest _ h).1,u⟩,fun i j => BlockTools.mono ?_ ((greatest _ h).2 i j)⟩
  rintro k ⟨w,r,d⟩
  have old : ¬N w := fun f => no ⟨a,⟨u,a,i,k,w,(greatest _ h).1,j,r,f,comp d upper,.inl rfl⟩,h,y⟩
  exact ⟨w,⟨r,old⟩,fun z m => ⟨e.closed _ _ _ _ u r old z m,d _ m⟩⟩

/-- A simultaneous certificate for all potential ports collapses the flag
    to a lookup and also determines every newly introduced object. -/
theorem automatic (cert : sub (port G B N) (live G)) :
    (gain G B N ↔ ∃ x, port G B N x ∧ ¬live (before G B N) x) ∧
    ∀ x, ¬B x → (live G x ↔ free G B x) := by
  constructor
  · rw [direct e]
    exact ⟨fun ⟨x,p,_,n⟩ => ⟨x,p,n⟩,fun ⟨x,p,n⟩ => ⟨x,p,cert _ p,n⟩⟩
  intro x b
  refine ⟨upper _,fun h => ?_⟩
  let S := fun z => live G z ∨ (¬B z ∧ free G B z)
  refine ⟨S,?_,.inr ⟨b,h⟩⟩
  rintro a (l|⟨u,m⟩)
  · exact mono G (fun _ q => Or.inl q) _ (greatest _ l)
  have r := (respond G B B a m).2 u
  refine ⟨r.1,fun i j => BlockTools.mono ?_ (r.2 i j)⟩
  rintro k ⟨w,g,d⟩
  refine ⟨w,g,fun z v => ?_⟩
  by_cases q : B z
  · exact .inl (cert _ ⟨q,a,i,k,w,r.1,j,g,e.fresh _ _ _ _ u g,d,.inr v⟩)
  exact .inr ⟨q,d _ v⟩

end KeyedPort
