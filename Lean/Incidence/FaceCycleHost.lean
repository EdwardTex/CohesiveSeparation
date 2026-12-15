import FaceOrientation

namespace FaceCycleHost
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceFront FaceMass FaceSides Cone
open FaceBlocks (nil)
open FaceAnchor (tour)
open Mass (num)
variable {V : Type} {D : List V} {P : V → Fin 3} {X : SetOf V} {x y : V} {k c t : Nat}

abbrev arc (a b : Fin 3) := (a.val+1)%3=b.val
def graph (P : V → Fin 3) (x y : V) := arc (P x) (P y)

theorem asym (x y) : graph P x y → ¬graph P y x :=
  (by decide : ∀ i j : Fin 3, arc i j → ¬arc j i) (P x) (P y)

theorem pairOK (e : P x ≠ P y) : tour (graph P) (pair x y) := by
  have alt : graph P x y ∨ graph P y x :=
    (by decide : ∀ i j : Fin 3, i ≠ j → arc i j ∨ arc j i) _ _ e
  have loop (v) : ¬graph P v v := fun a => asym _ _ a a
  constructor
  · intro a b i j n
    rcases inside.mp i with rfl|rfl <;> rcases inside.mp j with rfl|rfl
    · exact (n rfl).elim
    · exact alt
    · exact alt.symm
    exact (n rfl).elim
  intro a b z i j l u v
  have ab : a ≠ b := fun h => loop _ (h ▸ u)
  have bz : b ≠ z := fun h => loop _ (h ▸ v)
  have az : a ≠ z := fun h => asym _ _ u (h.symm ▸ v)
  rcases inside.mp i with rfl|rfl <;> rcases inside.mp j with rfl|rfl <;>
    rcases inside.mp l with rfl|rfl <;> contradiction

theorem few (h : tour (graph P) X) (i : X x) (j : X y) (e : x ≠ y) :
    P x ≠ P y ∧ sub X (pair x y) := by
  have oneWay (u v) (a : X u) (b : X v) (n : u ≠ v) : P u ≠ P v := by
    intro f
    have q := h.1 _ _ a b n
    unfold graph at q
    rw [f] at q
    exact (by decide : ∀ v : Fin 3, ¬(arc v v ∨ arc v v)) _ q
  refine ⟨oneWay _ _ i j e,?_⟩
  intro z l
  apply inside.mpr
  apply Classical.byContradiction
  intro no
  have cyc : ∀ a b c : Fin 3, a ≠ b → c ≠ a → c ≠ b →
      (arc a b ∧ arc b c ∧ ¬arc a c) ∨ (arc b a ∧ arc a c ∧ ¬arc b c) := by decide
  rcases cyc _ _ _ (oneWay _ _ i j e)
      (oneWay _ _ l i (fun r => no (.inl r))) (oneWay _ _ l j (fun r => no (.inr r))) with
    ⟨a,b,c⟩|⟨a,b,c⟩
  · exact c (h.2 _ _ _ i j l a b)
  exact c (h.2 _ _ _ j i l a b)

theorem cap (g : Ground D) (P : V → Fin 3) : limit D 2 (tour (graph P)) := by
  intro X h
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨x,i,_⟩ := gap (D:=D) (A:=nil _) (B:=X) (by rw [FaceBlocks.zero]; omega)
  obtain ⟨y,j,n⟩ := gap (D:=D) (A:=put (nil _) x) (B:=X) (by rw [one g]; omega)
  have e : x ≠ y := fun q => n (.inr q.symm)
  have a := Mass.mono D (fun z _ => (few h i j e).2 z)
  rw [twins g e] at a
  omega

def part (P : V → Fin 3) (i : Fin 3) := fun x => P x=i

structure Sizes (D : List V) (P : V → Fin 3) (c t : Nat) : Prop where
  g : Ground D
  pos : 0 < c
  le : t ≤ c
  all : D.length=c+c+t
  lo : num D (part P 0)=c
  mid : num D (part P 1)=c
  hi : num D (part P 2)=t

theorem degree (s : Sizes D P c t) (x : V) : Many (c+t) (fun y => P x ≠ P y) := by
  have b : num D (part P (P x)) ≤ c := by
    have h : P x=0 ∨ P x=1 ∨ P x=2 := (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) _
    rcases h with e|e|e
    · rw [e,s.lo]; exact Nat.le_refl _
    · rw [e,s.mid]; exact Nat.le_refl _
    rw [e,s.hi]; exact s.le
  have z : num D (FaceBlocks.full _) ≤ num D (part P (P x)) + num D (fun y => P x ≠ P y) := by
    apply Mass.union
    intro y _ _
    by_cases n : P x=P y
    · exact .inl n.symm
    exact .inr n
  rw [FaceBlocks.allSize,s.all] at z
  exact (many s.g).mpr (by omega)

theorem certificate (s : Sizes D P c t) : cert D 1 2 (c+t) (tour (graph P)) := by
  let C := fun T => tour (graph P) T ∧ num D T=2
  have sup (x : V) : Many (c+t) (fun T => C T ∧ T x) := by
    apply mapMany (fun y T => P x ≠ P y ∧ T=pair x y) _ _ (degree s x)
    · intro y e
      exact ⟨_,⟨⟨pairOK e,twins s.g (fun a => e (congrArg P a))⟩,inside.mpr (.inl rfl)⟩,e,rfl⟩
    rintro y z _ ⟨n,rfl⟩ ⟨_,f⟩
    have j : pair x z y := by rw [← f]; exact .inr rfl
    exact (inside.mp j).resolve_left (fun e => n (congrArg P e.symm))
  have h := s.pos
  obtain ⟨x,_⟩ := List.exists_mem_of_length_pos (show 0 < D.length by rw [s.all]; omega)
  obtain ⟨f,a,_⟩ := sup x
  refine ⟨C,⟨_,(a ⟨0,by omega⟩).1⟩,fun _ h => h,?_⟩
  intro W _ Y _ r
  obtain ⟨y,i,_⟩ := gap (D:=D) (A:=nil _) (B:=Y) (by rw [FaceBlocks.zero,r]; omega)
  have z : put (nil V) y=Y := same s.g (fun _ p => p.elim False.elim (fun e => e.symm ▸ i))
    (by rw [one s.g,r])
  rw [← z]
  exact BlockTools.mono (fun _ m => ⟨m.1,fun _ p => p.elim False.elim (fun e => e.symm ▸ m.2)⟩) (sup y)
end FaceCycleHost
