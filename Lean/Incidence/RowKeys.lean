import FaceBudget
import QuotaTransfer

namespace RowKeys
open DeltaFamily FaceCount FaceProduct FaceLink Cone
open Mass (num)
variable {V I K : Type} {D : List V} {P Q C : Family V} {E X T : SetOf V}
  {d m p : Nat} {k : I → Nat} {f : I → SetOf V → K}

/-- Every row has one (possibly shared) key per demand. -/
def graph (D : List V) (P : Family V) (d m : Nat) (k : I → Nat) (f : I → SetOf V → K) :
    Keyed.Graph (SetOf V) I K (SetOf V) :=
  ⟨fun X => P X ∧ num D X=d,fun _ _ => True,fun _ => k,
   fun X i z W => P W ∧ num D W=m ∧ sub X W ∧ f i W=z,
   fun W X => num D X=d ∧ sub X W⟩

def survives (D : List V) (P : Family V) (d m : Nat) (k : I → Nat) (f : I → SetOf V → K) :=
  Keyed.live (graph D P d m k f)

def active (D : List V) (P : Family V) (d m : Nat) (k : I → Nat) (f : I → SetOf V → K)
    (W : SetOf V) :=
  P W ∧ num D W=m ∧ ∀ X, num D X=d → sub X W → survives D P d m k f X

def credit (f : I → SetOf V → K) (C : Family V) (X : SetOf V) (i : I) (z : K) :=
  ∃ W, C W ∧ sub X W ∧ f i W=z

structure Stable (D : List V) (P C : Family V) (d m : Nat) (k : I → Nat)
    (f : I → SetOf V → K) : Prop where
  top : ∀ W, C W → P W ∧ num D W=m
  pay : ∀ X, num D X=d → occurs C X → ∀ i, Many (k i) (credit f C X i)

def passes (D : List V) (P : Family V) (d m : Nat) (k : I → Nat) (f : I → SetOf V → K) :=
  ∃ W, active D P d m k f W

def gain (D : List V) (P : Family V) (E : SetOf V) (d m : Nat) (k : I → Nat)
    (f : I → SetOf V → K) :=
  ∃ X, old P E X ∧ num D X=d ∧ survives D P d m k f X ∧ ¬survives D (old P E) d m k f X

theorem extensions (u : survives D P d m k f X) (i : I) :
    Many (k i) (credit f (active D P d m k f) X i) := by
  apply BlockTools.mono _ ((Keyed.greatest X u).2 i trivial)
  rintro z ⟨W,⟨w,n,v,e⟩,t⟩
  exact ⟨_,⟨w,n,fun Y y l => t Y ⟨y,l⟩⟩,v,e⟩

theorem stable (D : List V) (P : Family V) (d m : Nat) (k : I → Nat) (f : I → SetOf V → K) :
    Stable D P (active D P d m k f) d m k f := by
  refine ⟨fun _ w => ⟨w.1,w.2.1⟩,?_⟩
  rintro X n ⟨W,w,v⟩
  exact extensions (w.2.2 _ n v)

theorem greatest (h : hereditary P) (r : Stable D P C d m k f) :
    sub C (active D P d m k f) := by
  let S := fun X => num D X=d ∧ occurs C X
  have ok : sub S (Keyed.step (graph D P d m k f) S) := by
    rintro X ⟨n,W,w,v⟩
    refine ⟨⟨h _ _ v (r.top _ w).1,n⟩,fun i _ => BlockTools.mono ?_ (r.pay X n ⟨_,w,v⟩ i)⟩
    rintro z ⟨T,t,b,e⟩
    exact ⟨_,⟨(r.top _ t).1,(r.top _ t).2,b,e⟩,fun Y q => ⟨q.1,_,t,q.2⟩⟩
  exact fun W w => ⟨(r.top _ w).1,(r.top _ w).2,fun _ n l => ⟨S,ok,n,_,w,l⟩⟩

theorem first (h : hereditary P) (u : gain D P E d m k f) :
    ∃ W, sub E W ∧ active D P d m k f W := by
  obtain ⟨X,a,n,t,b⟩ := u
  apply Classical.byContradiction
  intro no
  let C := active D P d m k f
  have r : Stable D (old P E) C d m k f :=
    ⟨fun W w => ⟨⟨w.1,fun i => no ⟨W,i,w⟩⟩,w.2.1⟩,(stable D P d m k f).pay⟩
  have her : hereditary (old P E) := fun _ _ j l => ⟨h _ _ j l.1,fun v => l.2 (comp v j)⟩
  apply b
  apply (show Keyed.step (graph D (old P E) d m k f) (survives D (old P E) d m k f) X →
    survives D (old P E) d m k f X from by unfold survives; rw [Keyed.fixed]; exact id)
  refine ⟨⟨a,n⟩,fun i _ => BlockTools.mono ?_ (extensions t i)⟩
  rintro z ⟨W,w,v,e⟩
  have y := greatest her r W w
  exact ⟨_,⟨y.1,y.2.1,v,e⟩,fun Y q => y.2.2 Y q.1 q.2⟩

theorem extract (h : hereditary P) (u : gain D P E (num D E+d) (num D E+m) k f) :
    passes D (link P E) d m k (fun i W => f i (union E W)) := by
  obtain ⟨W,j,w⟩ := first h u
  let C := active D P (num D E+d) (num D E+m) k f
  let R := fun Y => away E Y ∧ C (union E Y)
  have stripRow (T) (i : sub E T) (t : C T) : R (rest T E) :=
    ⟨fun _ v => v.2,by rwa [attach i]⟩
  refine ⟨_,greatest (FaceLink.down h) (C:=R) ?_ _ (stripRow _ j w)⟩
  constructor
  · intro U a
    exact ⟨⟨a.1,a.2.1⟩,Nat.add_left_cancel ((size a.1).symm.trans a.2.2.1)⟩
  rintro X n ⟨T,t,v⟩ i
  have g : away E X := fun _ l => t.1 _ (v _ l)
  have z := t.2.2.2 (union E X) (by rw [size g,n]) (fun x b => b.imp_right (v x))
  apply BlockTools.mono _ (extensions z i)
  rintro c ⟨Y,y,a,e⟩
  have r : sub E Y := fun _ b => a _ (.inl b)
  exact ⟨_,stripRow _ r y,fun _ b => ⟨a _ (.inr b),g _ b⟩,by dsimp; rwa [attach r]⟩

theorem change (e : FaceGlobal.agrees D p P Q) (l : p ≤ d) (t : p ≤ m) :
    gain D P E d m k f ↔ gain D Q E d m k f := by
  have same {A B : Family V} (a : FaceGlobal.agrees D p A B) :
      graph D A d m k f=graph D B d m k f := by
    have pair (j : Nat) (n : p ≤ j) (X : SetOf V) :
        (A X ∧ num D X=j) = (B X ∧ num D X=j) := by
      by_cases y : num D X=j
      · exact propext (and_congr_left' (a _ (by omega)))
      simp [y]
    unfold graph; congr 1
    · funext X; exact pair d l X
    funext X i z W; rw [← and_assoc,← and_assoc, pair m t W]; simp only [and_assoc]
  have y : FaceGlobal.agrees D p (old P E) (old Q E) := fun W n => and_congr_left' (e W n)
  unfold gain survives
  rw [same e,same y]
  have w : ∀ X, (old P E X ∧ num D X=d) ↔ (old Q E X ∧ num D X=d) := by
    intro X
    by_cases b : num D X=d
    · exact and_congr_left' (y X (by omega))
    simp [b]
  simp only [← and_assoc,w]
end RowKeys
