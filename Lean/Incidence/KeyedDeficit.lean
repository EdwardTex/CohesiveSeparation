import KeyedPort

/- A second boundary computation. With all possible recipients pinned,
   a failed demand is an upper bound even in the presence of feedback. -/
namespace KeyedDeficit
open DeltaFamily Keyed KeyedPort Cone
variable {A I K W : Type} {G H : Graph A I K W} {B P S : SetOf A}
  {N : SetOf W} {x : A} {i : I}

def credit (G : Graph A I K W) (S : SetOf A) (x : A) (i : I) (k : K) :=
  ∃ w, G.rule x i k w ∧ sub (G.dep w) S

def deficit (G : Graph A I K W) (P : SetOf A) (x : A) (i : I) :=
  P x ∧ G.asks x i ∧ ¬Many (G.need x i) (credit G (free G P) x i)

theorem pin (b : P x) : free G P x :=
  ⟨P,fun _ p => ⟨fun _ => p,fun n => (n p).elim⟩,b⟩

theorem cap (a : ∀ x, S x → ¬P x → step G S x) : sub S (free G P) :=
  fun _ m => ⟨_,fun y n => ⟨id,a y n⟩,m⟩

theorem exactPins (p : sub P (live G)) : free G P = live G := by
  refine antisym (fun x m => ⟨free G P,?_,m⟩) upper
  intro y l
  by_cases z : P y
  · exact mono _ upper _ (greatest y (p _ z))
  exact (respond _ _ _ _ l).2 z

theorem harder (p : sub P (live G))
    (h : ∀ U, sub (step H U) (step G U)) : sub (free H P) (live G) := by
  rw [←exactPins p]
  exact cap (fun x m n => h _ x ((respond _ _ _ _ m).2 n))

theorem test (obj : sub P G.obj) :
    sub P (live G) ↔ ∀ y j, ¬deficit G P y j := by
  constructor
  · rintro l y j ⟨p,a,n⟩
    exact n ((mono _ upper _ (greatest _ (l _ p))).2 j a)
  intro pass
  apply pins (T:=P)
  refine ⟨fun _ => id,fun y p => ⟨obj y p,fun j a => ?_⟩⟩
  exact Classical.byContradiction fun bad => pass y j ⟨p,a,bad⟩

theorem ceiling (d : deficit G P x i)
    (a : ∀ y, S y → ¬P y → step G S y) :
    ¬Many (G.need x i) (credit G S x i) := by
  intro u
  apply d.2.2
  apply BlockTools.mono _ u
  rintro k ⟨w,b,l⟩
  exact ⟨w,b,comp l (cap a)⟩

variable (ed : Edit G B N)
include ed

/-- All apparent new objects really do pass when just the ports are pinned. -/
theorem saturate (x : A) (n : ¬B x) (h : free G B x) :
    free G (port G B N) x := by
  let T := fun y => port G B N y ∨ (¬B y ∧ free G B y)
  refine cap (S:=T) ?_ x (.inr ⟨n,h⟩)
  rintro y (p|⟨m,l⟩) bad
  · exact (bad p).elim
  have g := (respond G B B _ l).2 m
  refine ⟨g.1,fun i a => BlockTools.mono ?_ (g.2 i a)⟩
  rintro k ⟨w,r,d⟩
  refine ⟨w,r,fun z v => ?_⟩
  by_cases b : B z
  · exact .inl ⟨b,y,i,k,w,g.1,a,r,ed.fresh _ _ _ _ m r,d,.inr v⟩
  exact .inr ⟨b,d _ v⟩

theorem useful (p : port G B N x)
    (recip : ∀ y i k w, G.rule y i k w → N w → G.dep w x → ∃ j k, G.asks x j ∧ G.rule x j k w) :
    ∃ j k w, G.asks x j ∧ G.rule x j k w ∧ N w ∧
      sub (G.dep w) (free G (port G B N)) := by
  obtain ⟨_,y,i,k,w,o,a,r,n,d,z⟩ := p
  have all : sub (G.dep w) (free G (port G B N)) := by
    intro u v
    by_cases b : B u
    · exact pin ⟨b,y,i,k,w,o,a,r,n,d,.inr v⟩
    exact saturate ed u b (d _ v)
  rcases z with e|v
  · subst y
    exact ⟨i,k,w,a,r,n,all⟩
  obtain ⟨j,k',l,t⟩ := recip y i k w r n v
  exact ⟨j,k',w,l,t,n,all⟩

theorem classify (obj : sub (port G B N) G.obj) :
    (∃ x i, deficit G (port G B N) x i) ∨
    ((gain G B N ↔ ∃ x, port G B N x ∧ ¬live (before G B N) x) ∧
     ∀ x, ¬B x → (live G x ↔ free G B x)) := by
  by_cases d : ∃ x i, deficit G (port G B N) x i
  · exact .inl d
  exact .inr (automatic ed ((test obj).mpr (fun y j b => d ⟨y,j,b⟩)))

omit ed in
/-- When the new support and the deficient demand coincide, one unit
    of feedback is still necessary, and insufficient before the edit. -/
theorem shared {need post pre : Nat} (less : post < need) (rise : pre < post) :
    let pad := need - post - 1
    post + pad < need ∧ pre + pad + 1 < need ∧ post + pad + 1 = need := by
  dsimp
  omega

end KeyedDeficit
