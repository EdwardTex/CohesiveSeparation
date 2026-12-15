import FaceCycleHost

namespace FaceCyclic
open DeltaFamily FaceCount FaceProduct FaceLink FaceMass FaceSides FaceCycleHost Cone
open FaceBlocks (nil both full)
open FaceAnchor (tour)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {P : V → Fin 3} {X : SetOf V} {x y : V} {k c t : Nat}

theorem hasPair (s : Sizes D P c t) (h : maximal (tour (graph P)) X) :
    ∃ x y, X x ∧ X y ∧ x ≠ y := by
  have pos := s.pos
  obtain ⟨a,_⟩ := List.exists_mem_of_length_pos (show 0 < D.length by rw [s.all]; omega)
  have nonempty : ∃ x, X x := by
    obtain ⟨f,p,_⟩ := degree s a
    let i : Fin (c+t) := ⟨0,by omega⟩
    by_cases b : ∃ x, X x
    · exact b
    exact ⟨a,h.2 _ (pairOK (p i)) (fun _ j => (b ⟨_,j⟩).elim) a (inside.mpr (.inl rfl))⟩
  obtain ⟨x,j⟩ := nonempty
  obtain ⟨f,p,_⟩ := degree s x
  let i : Fin (c+t) := ⟨0,by omega⟩
  apply Classical.byContradiction
  intro n
  have r : sub X (pair x (f i)) :=
    fun _ u => inside.mpr (.inl (Classical.byContradiction fun e => n ⟨_,_,u,j,e⟩))
  exact n ⟨_,_,j,h.2 _ (pairOK (p i)) r _ (.inr rfl),fun e => p i (congrArg P e)⟩

theorem degreeBound (s : Sizes D P c t) (o : Ground Ω) (x : V) :
    num Ω (FaceMass.step (maximal (tour (graph P))) (nil V) x) ≤
      c+t+(if part P 2 x then 1 else 0)*(c-t) := by
  have b : num D (fun y => P x ≠ P y) + num D (part P (P x)) ≤ D.length := by
    rw [← FaceBlocks.allSize]
    exact Mass.disj _ (fun _ _ i j => i j.symm) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have l : num D (fun y => P x ≠ P y) ≤ c+t+(if part P 2 x then 1 else 0)*(c-t) := by
    rw [s.all] at b
    have h : P x=0 ∨ P x=1 ∨ P x=2 := (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) _
    rcases h with e|e|e
    · rw [e,s.lo] at b; simp [part,e] at b ⊢; omega
    · rw [e,s.mid] at b; simp [part,e] at b ⊢; omega
    rw [e,s.hi] at b; simp [part,e] at b ⊢; omega
  apply Nat.le_trans _ l
  apply (many s.g).mp
  apply mapMany (fun T y => T=pair x y) _ (fun _ _ _ a b => a.trans b.symm)
    (enumerate o (FaceMass.step (maximal (tour (graph P))) (nil V) x))
  rintro T ⟨p,i,_⟩
  obtain ⟨u,v,a,b,e⟩ := hasPair s p
  have alt : ∃ y, T y ∧ x ≠ y := by
    by_cases j : x=u
    · exact ⟨v,b,j.symm ▸ e⟩
    exact ⟨u,a,j⟩
  obtain ⟨y,r,z⟩ := alt
  obtain ⟨l,m⟩ := few p.1 i r z
  exact ⟨y,l,antisym m (fun _ j => (inside.mp j).elim (fun e => e.symm ▸ i) (fun e => e.symm ▸ r))⟩

theorem bound (s : Sizes D P c t) :
    ¬Many (c*(c+t)+c*t+1) (maximal (tour (graph P))) := by
  obtain ⟨Ω,o⟩ := FaceMass.ground s.g
  have n : fixed D (maximal (tour (graph P))) (nil V) 2 := by
    intro W h
    obtain ⟨x,y,i,j,e⟩ := hasPair s h
    have r : W=pair x y := antisym (few h.1 i j e).2 (fun _ b =>
      (inside.mp b).elim (fun q => q.symm ▸ i) (fun q => q.symm ▸ j))
    exact ⟨fun _ a => a.elim,by rw [r,twins s.g e,FaceBlocks.zero]⟩
  have b := FaceMass.compare (D:=D) (degreeBound s o)
  have r : sum D (fun _ => c+t)=D.length*(c+t) := by
    clear s b n
    induction D with
    | nil => simp [sum]
    | cons x L ih => rw [sum,List.length_cons,ih,Nat.succ_mul,Nat.add_comm]
  rw [balance D Ω n,sumAdd,r,scale,indicator,s.hi,s.all] at b
  have eq : (c+c+t)*(c+t)+t*(c-t)=(c*(c+t)+c*t)*2 := by
    have m : t*(c-t)+t*t=t*c := by rw [← Nat.mul_add,Nat.sub_add_cancel s.le]
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_add t,Nat.mul_two,Nat.mul_comm c t]
    omega
  rw [eq] at b
  have z := Nat.le_of_mul_le_mul_right b (by decide : 0 < 2)
  exact fun h => Nat.not_lt_of_ge z ((many o).mp h)

def color (c t : Nat) : (Fin c ⊕ Fin c ⊕ Fin t) → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def domain (c t : Nat) :=
  both (List.finRange c) (both (List.finRange c) (List.finRange t))

theorem parts (h : 0 < c) (le : t ≤ c) : Sizes (domain c t) (color c t) c t := by
  have cond {A : Type} (L : List A) : L.filter (fun _ => true) = L := by induction L <;> simp_all
  have never {A : Type} (L : List A) : L.filter (fun _ => false) = [] := by induction L <;> simp_all
  have z : Ground (domain c t) :=
    FaceBlocks.unionGround (FaceBlocks.ground _) (FaceBlocks.unionGround
      (FaceBlocks.ground _) (FaceBlocks.ground _))
  refine ⟨z,h,le,by simp [domain,both,Nat.add_assoc],?_,?_,?_⟩ <;>
    simp [domain,FaceBlocks.add,FaceBlocks.left,FaceBlocks.right,part,color,num,
      MoonBound.inside,both,List.filter_map,Function.comp_def,cond,never]

/-- A cyclic orientation on classes of sizes ceil(k/2), ceil(k/2),
    floor(k/2) realizes the external optimum for every k. -/
theorem realize (hk : 2 ≤ k) :
    ∃ (V : Type) (D : List V) (G : V → V → Prop),
      Ground D ∧ (∀ x y, G x y → ¬G y x) ∧ limit D 2 (tour G) ∧
      cert D 1 2 k (tour G) ∧ ¬Many (FaceOrientation.price k+1) (maximal (tour G)) := by
  let c := (k+1)/2
  have s := parts (c:=c) (t:=k-c) (by dsimp [c]; omega) (by dsimp [c]; omega)
  have e : c+(k-c)=k := by dsimp [c]; omega
  have v := FaceCycleHost.certificate s
  have b := bound s
  rw [e] at v b
  exact ⟨_,_,_,s.g,asym,FaceCycleHost.cap s.g _,v,b⟩
end FaceCyclic
