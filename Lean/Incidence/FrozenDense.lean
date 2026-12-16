import FaceBranch

/- Support certificates with arbitrarily many additional universal vertices.
   Each list contains the vertex itself and the neighbours to omit. -/
namespace FrozenDense
open Cone BlockTools
variable {V : Type} {S : V → Prop} {G : V → V → Prop} {m n b : Nat}

theorem avoid (L : List V) (small : L.length ≤ b) (size : Many (m+1+b) S) :
    Many (m+1) (fun w => S w ∧ w ∉ L) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨M,k,c⟩ := FaceBranch.shortlist h
  have z := bound (xs:=L++M) size (fun w p => List.mem_append.mpr
    (Classical.or_iff_not_imp_left.mpr (fun q => c w ⟨p,q⟩)))
  rw [List.length_append] at z
  omega

def both (a b : List (Fin n)) := a ++ b.filter (fun i => decide (i ∉ a))

def valid (H : Fin n → List (Fin n)) (b : Nat) :=
  (∀ i, (H i).length + 1 ≤ b) ∧
  (∀ i j, j ∉ H i → (both (H i) (H j)).length ≤ b)

instance (H : Fin n → List (Fin n)) (b : Nat) : Decidable (valid H b) := by
  unfold valid
  infer_instance

def holes (H : Fin n → List (Fin n)) (f : Fin n → V) (t : V → Option (Fin n)) (x : V) :=
  match t x with
  | some i => (H i).map f
  | none => [x]

theorem cover {H : Fin n → List (Fin n)} (ok : valid H b) (lo : 2 ≤ b)
    (f : Fin n → V) (t : V → Option (Fin n)) (tag : ∀ x i, t x = some i → f i = x)
    (x y : V) (e : y ∉ holes H f t x) :
    ∃ L : List V, L.length ≤ b ∧ ∀ z, z ∉ L → z ∉ holes H f t x ∧ z ∉ holes H f t y := by
  unfold holes at *
  cases hx : t x <;> cases hy : t y
  · exact ⟨[x]++[y],lo,by simp⟩
  · rename_i j
    refine ⟨[x]++(H j).map f,?_,by simp⟩
    simpa [Nat.add_comm] using ok.1 j
  · rename_i i
    refine ⟨(H i).map f++[y],?_,by simp⟩
    simpa using ok.1 i
  · rename_i i j
    rw [hx] at e
    have ne : j ∉ H i := fun p => e (List.mem_map.mpr ⟨j,p,tag _ _ hy⟩)
    refine ⟨(both (H i) (H j)).map f,by simpa using ok.2 i j ne,fun z nz => ⟨?_,?_⟩⟩
    · rintro h
      obtain ⟨a,p,rfl⟩ := List.mem_map.mp h
      exact nz (List.mem_map.mpr ⟨a,List.mem_append.mpr (.inl p),rfl⟩)
    · rintro h
      obtain ⟨a,p,rfl⟩ := List.mem_map.mp h
      refine nz (List.mem_map.mpr ⟨a,List.mem_append.mpr ?_,rfl⟩)
      by_cases q : a ∈ H i
      · exact .inl q
      exact .inr (List.mem_filter.mpr ⟨p,decide_eq_true (by exact q)⟩)

theorem force {H : Fin n → List (Fin n)} (ok : valid H b) (lo : 2 ≤ b)
    (f : Fin n → V) (t : V → Option (Fin n)) (tag : ∀ x i, t x = some i → f i = x)
    (size : Many (m+1+b) S)
    (edges : ∀ x y, S x → S y → y ∉ holes H f t x → G x y)
    {x y : V} (a : S x) (c : S y) (e : y ∉ holes H f t x) :
    edgeAt G (m+1) x y := by
  refine ⟨fun i j => S i ∧ S j ∧ j ∉ holes H f t i,⟨a,c,e⟩,
    fun i j p => edges i j p.1 p.2.1 p.2.2,?_⟩
  intro i j p
  obtain ⟨L,s,h⟩ := cover ok lo f t tag i j p.2.2
  exact ⟨p,mono (fun z q => ⟨⟨p.1,q.1,(h z q.2).1⟩,p.2.1,q.1,(h z q.2).2⟩)
    (avoid L s size)⟩

-- Three independent pairs.
def triple : Fin 6 → List (Fin 6) :=
  fun i => if i.val < 2 then [0,1] else if i.val < 4 then [2,3] else [4,5]

-- u,u',d,d',v,j,k,a,b. The last two holes v and one different singleton each.
def cross : Fin 9 → List (Fin 9)
  | 0 | 1 => [0,1]
  | 2 | 3 => [2,3]
  | 4 => [4,7,8]
  | 5 => [5,7]
  | 6 => [6,8]
  | 7 => [7,4,5]
  | _ => [8,4,6]

theorem three : valid triple 4 := by decide
set_option maxRecDepth 4096 in
theorem two : valid cross 5 := by decide

end FrozenDense
