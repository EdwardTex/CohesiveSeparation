import Cohesive
namespace Cohesive
variable {V : Type} {B : V → V → Bool} {S : Layers V} {k b : Nat}

def Aux (i : C) := i ≠ 0 ∧ i ≠ 1
def Caps (S : Layers V) (k : Nat) := ∀ i, Aux i → size S i ≤ k

def Core (B : V → V → Bool) (k : Nat) (X Y : List V) :=
  X.Nodup ∧ Y.Nodup ∧ k ≤ X.length ∧ k ≤ Y.length ∧
  (∀ x ∈ X, k ≤ Y.countP (B x)) ∧ (∀ y ∈ Y, k ≤ X.countP (fun x => B x y))

theorem noShort {w : C → Nat} {i j l : C} (ij : i ≠ j)
    (li : l ≠ i) (lj : l ≠ j) (a : w i = 0) (d : w j = 0)
    (lo : 5*k ≤ total w) (bound : ∀ r, r ≠ l → w r ≤ k) : k ≤ w l := by
  by_cases ok : k ≤ w l
  · exact ok
  have all : ∀ r, w r ≤ k := by
    intro r
    by_cases rl : r = l
    · subst r; omega
    exact bound r rl
  exact Nat.le_of_eq (squeeze w i j ij a d k lo all l li lj).symm

theorem variablePresent (h : Valid S (host B) k b) (hk : 0 < k) (capS : Caps S k) :
    (∃ x, x ∈ S 0) ∨ (∃ y, y ∈ S 1) := by
  by_cases p : ∃ x, x ∈ S 0
  · exact Or.inl p
  by_cases q : ∃ y, y ∈ S 1
  · exact Or.inr q
  obtain ⟨i,x,j,y,e⟩ := h.nonempty
  have ni : i ≠ 0 := by intro eq; subst i; exact p ⟨x,e.1⟩
  have nj : j ≠ 0 := by intro eq; subst j; exact p ⟨y,e.2.1⟩
  have empty (r : C) (hr : ¬∃ z, z ∈ S r) : size S r = 0 := by
    by_cases pos : 0 < size S r
    · exact False.elim (hr (List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)))
    omega
  obtain ⟨a,d,c⟩ := basic h i j x y
  have all : ∀ r, size S r ≤ k := by
    intro r
    by_cases u : r = 0
    · rw [u, empty 0 p]; omega
    by_cases v : r = 1
    · rw [v, empty 1 q]; omega
    exact capS r ⟨u,v⟩
  have t := squeeze _ i j (diff h e) a d k (lower h e)
    (fun r => Nat.le_trans (c r) (all r)) 0 (Ne.symm ni) (Ne.symm nj)
  have := c 0
  have := empty 0 p
  omega

theorem forced (h : Valid S (host B) k b) (capS : Caps S k)
    {x y : V} (e : Edge S (host B) 0 x 1 y) :
    ∀ r, Aux r → size S r = k := by
  obtain ⟨a,d,c⟩ := basic h 0 1 x y
  have all : ∀ r, common S (host B) 0 x 1 y r ≤ k := by
    intro r
    by_cases u : r = 0
    · rw [u,a]; omega
    by_cases v : r = 1
    · rw [v,d]; omega
    exact Nat.le_trans (c r) (capS r ⟨u,v⟩)
  intro r hr
  have := squeeze _ 0 1 (diff h e) a d k (lower h e) all r hr.1 hr.2
  have := c r
  have := capS r hr
  omega

theorem hasAux (h : Valid S (host B) k b) (hk : 0 < k) (capS : Caps S k) :
    ∃ r, Aux r ∧ ∃ z, z ∈ S r := by
  have doneAB {x y : V} (e : Edge S (host B) 0 x 1 y) :
      ∃ r, Aux r ∧ ∃ z, z ∈ S r := by
    have a : Aux 2 := by unfold Aux; decide
    have f := forced h capS e 2 a
    exact ⟨2,a,List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
      (show 0 < size S 2 by omega))⟩
  rcases variablePresent h hk capS with ⟨x,hx⟩|⟨y,hy⟩
  · obtain ⟨r,z,e⟩ := h.active 0 x hx
    by_cases a : r = 1
    · subst r; exact doneAB e
    exact ⟨r,⟨Ne.symm (diff h e),a⟩,z,e.2.1⟩
  · obtain ⟨r,z,e⟩ := h.active 1 y hy
    by_cases a : r = 0
    · subst r
      exact doneAB (x := z) (y := y) ⟨e.2.1,hy,(h.sym _ _ _ _).trans e.2.2⟩
    exact ⟨r,⟨a,Ne.symm (diff h e)⟩,z,e.2.1⟩

theorem project (h : Valid S (host B) k b) (hk : 0 < k) (capS : Caps S k) :
    Core B k (S 0) (S 1) ∧ ∀ r, Aux r → size S r = k := by
  obtain ⟨r,ar,z,hz⟩ := hasAux h hk capS
  obtain ⟨r0,r1⟩ := ar
  have left (x) (hx : x ∈ S 0) : k ≤ (S 1).countP (B x) := by
    have e : Edge S (host B) 0 x r z := ⟨hx,hz,by simp [host,r0,r1,Ne.symm r0]⟩
    obtain ⟨a,d,c⟩ := basic h 0 r x z
    have t := noShort (diff h e) (by decide : (1:C) ≠ 0) (Ne.symm r1) a d (lower h e)
      (by
        intro l hl
        by_cases u : l = 0
        · rw [u,a]; omega
        exact Nat.le_trans (c l) (capS l ⟨u,hl⟩))
    simpa [common,host,r0,r1] using t
  have right (y) (hy : y ∈ S 1) : k ≤ (S 0).countP (fun x => B x y) := by
    have e : Edge S (host B) 1 y r z := ⟨hy,hz,by simp [host,r0,r1,Ne.symm r1]⟩
    obtain ⟨a,d,c⟩ := basic h 1 r y z
    have t := noShort (diff h e) (by decide : (0:C) ≠ 1) (Ne.symm r0) a d (lower h e)
      (by
        intro l hl
        by_cases u : l = 1
        · rw [u,a]; omega
        exact Nat.le_trans (c l) (capS l ⟨hl,u⟩))
    simpa [common,host,r0,r1] using t
  have both : ∃ x y, Edge S (host B) 0 x 1 y := by
    rcases variablePresent h hk capS with ⟨x,hx⟩|⟨y,hy⟩
    · obtain ⟨y,hy,xy⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le hk (left x hx))
      exact ⟨x,y,hx,hy,by simpa [host] using xy⟩
    · obtain ⟨x,hx,xy⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le hk (right y hy))
      exact ⟨x,y,hx,hy,by simpa [host] using xy⟩
  obtain ⟨x,y,e⟩ := both
  exact ⟨⟨h.distinct 0,h.distinct 1,Nat.le_trans (right y e.2.1) List.countP_le_length,
    Nat.le_trans (left x e.1) List.countP_le_length,left,right⟩,forced h capS e⟩

theorem weight (fill : ∀ r, Aux r → size S r = k) :
    total (size S) = (S 0).length + (S 1).length + 5*k := by
  have f2 := fill 2 (by unfold Aux; decide)
  have f3 := fill 3 (by unfold Aux; decide)
  have f4 := fill 4 (by unfold Aux; decide)
  have f5 := fill 5 (by unfold Aux; decide)
  have f6 := fill 6 (by unfold Aux; decide)
  simp [total,colors,f2,f3,f4,f5,f6]
  unfold size
  omega

theorem enough (core : Core B k (S 0) (S 1)) (fill : ∀ r, Aux r → size S r = k)
    {i j : C} {x y : V} (e : Edge S (host B) i x j y) (ne : i ≠ j)
    (l : C) (li : l ≠ i) (lj : l ≠ j) :
    k ≤ common S (host B) i x j y l := by
  obtain ⟨_,_,nx,ny,left,right⟩ := core
  have ix := e.1
  have jy := e.2.1
  have il := Ne.symm li
  have jl := Ne.symm lj
  by_cases a : l = 0
  · subst l
    by_cases u : i = 1
    · subst i
      simpa [common,host,jl,Ne.symm ne] using right x ix
    by_cases v : j = 1
    · subst j
      simpa [common,host,il,u] using right y jy
    simpa [common,host,il,jl,u,v] using nx
  by_cases d : l = 1
  · subst l
    by_cases u : i = 0
    · subst i
      simpa [common,host,jl,Ne.symm ne] using left x ix
    by_cases v : j = 0
    · subst j
      simpa [common,host,il,u] using left y jy
    simpa [common,host,il,jl,u,v] using ny
  have t := fill l ⟨a,d⟩
  simp [common,host,il,jl,a,d]
  exact Nat.le_of_eq t.symm

theorem extend (hk : 0 < k) (core : Core B k (S 0) (S 1))
    (nd : ∀ l, (S l).Nodup) (fill : ∀ r, Aux r → size S r = k)
    (cost : (S 0).length + (S 1).length ≤ b) :
    Valid S (host B) k (b + 5*k) := by
  have occ (r) (ar : Aux r) : ∃ z, z ∈ S r := by
    have f := fill r ar
    exact List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
      (show 0 < size S r by omega))
  obtain ⟨z,hz⟩ := occ 2 (by unfold Aux; decide)
  obtain ⟨w,hw⟩ := occ 3 (by unfold Aux; decide)
  refine ⟨nd,hostSym B,by simp [host],?_,⟨2,z,3,w,hz,hw,by simp [host]⟩,?_,?_⟩
  · rw [weight fill]; omega
  · intro i x hx
    by_cases h : i = 2
    · subst i; exact ⟨3,w,hx,hw,by simp [host]⟩
    exact ⟨2,z,hx,hz,by simp [host,h]⟩
  · intro i x j y e a
    have ne : i ≠ j := by
      intro eq; subst j
      have := e.2.2
      simp [host] at this
    have mask (p : C → Bool) (hp : ∀ l, p l = true →
        cyc i j l = true ∨ flow i j l = true) :
        colors.countP p * k ≤ total (masked p (common S (host B) i x j y)) := by
      rw [← maskedConst]
      apply mono
      intro l
      unfold masked
      split
      · next hl =>
          obtain ⟨li,lj⟩ := endpoints i j l a (hp l hl)
          exact enough core fill e ne l li lj
      · exact Nat.le_refl _
    have c := mask (cyc i j) (fun _ h => Or.inl h)
    have f := mask (flow i j) (fun _ h => Or.inr h)
    rw [(template i j a).2.1] at c
    rw [(template i j a).2.2] at f
    exact ⟨c,f⟩

def SmallCore (B : V → V → Bool) (k b : Nat) :=
  ∃ X Y, Core B k X Y ∧ X.length + Y.length ≤ b

def Padded (B : V → V → Bool) (k b : Nat) :=
  ∃ S, Caps S k ∧ Valid S (host B) k b

theorem transfer (B : V → V → Bool) (hk : 0 < k) (b : Nat) :
    SmallCore B k b ↔ Padded B k (b + 5*k) := by
  constructor
  · rintro ⟨X,Y,h,c⟩
    let S : Layers V := fun i => if i = 0 then X else if i = 1 then Y else X.take k
    have sx : S 0 = X := rfl
    have sy : S 1 = Y := rfl
    have fill : ∀ r, Aux r → size S r = k := by
      intro r ar
      simp [size,S,ar.1,ar.2,List.length_take_of_le h.2.2.1]
    have nd : ∀ r, (S r).Nodup := by
      intro r
      unfold S
      split
      · exact h.1
      split
      · exact h.2.1
      exact h.1.sublist (List.take_sublist _ _)
    exact ⟨S,fun r ar => Nat.le_of_eq (fill r ar),extend hk h nd fill c⟩
  · rintro ⟨S,capS,h⟩
    obtain ⟨core,fill⟩ := project h hk capS
    have t := h.limit
    rw [weight fill] at t
    exact ⟨S 0,S 1,core,by omega⟩

#print axioms transfer
end Cohesive
