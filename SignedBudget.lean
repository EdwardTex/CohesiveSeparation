import SignedRing

/- A negative motif consists of two objects for a signed core or three
   for a signed truss. Recover maximal solutions by ordinary peeling on
   a list of masks. Only motifs fully contained in a solution contribute. -/
namespace SignedBudget
open DeltaFamily SignedRing
variable {V : Type}
abbrev Edges (V : Type) := List (List V)
def full (S : SetOf V) (e : List V) := ∀ x ∈ e, S x
def monotone (E : Edges V) (good : Family V) :=
  ∀ S T, good S → (∀ e ∈ E, full T e → full S e) → good T
def capped (p : Score V) (k : Nat) (good : Family V) : Family V :=
  fun S => good S ∧ ∀ x, S x → k ≤ p S x
def kernel (p : Score V) (k : Nat) (U : SetOf V) : SetOf V :=
  fun x => ∃ S, sub S U ∧ S x ∧ ∀ y, S y → k ≤ p S y

def masks (keep : Bool) : Edges V → List (SetOf V)
  | [] => [fun _ => True]
  | e::E => (masks keep E).flatMap fun U =>
    (if keep then [U] else []) ++ e.map (drop U)

variable {p : Score V} {k : Nat} {good : Family V} {S : SetOf V} {keep : Bool} {E : Edges V}

theorem cover (h : ∀ e ∈ E, full S e → keep = true) :
    ∃ U ∈ masks keep E, sub S U ∧ ∀ e ∈ E, full U e → full S e := by
  induction E with
  | nil => exact ⟨_,List.mem_singleton_self _,fun _ _ => trivial,by simp⟩
  | cons a l ih =>
    obtain ⟨U,m,s,g⟩ := ih (fun e v => h e (List.mem_cons_of_mem _ v))
    by_cases d : full S a
    · have u := h a (by simp) d
      refine ⟨U,List.mem_flatMap.mpr ⟨U,m,by simp [u]⟩,s,?_⟩
      intro e v w
      rcases List.mem_cons.mp v with rfl|t
      · exact d
      · exact g e t w
    have miss : ∃ x ∈ a, ¬S x := by
      apply Classical.byContradiction
      exact fun n => d (fun x y => Classical.byContradiction fun r => n ⟨x,y,r⟩)
    obtain ⟨x,y,r⟩ := miss
    refine ⟨drop U x,List.mem_flatMap.mpr ⟨U,m,List.mem_append_right _
      (List.mem_map.mpr ⟨x,y,rfl⟩)⟩,fun z t => ⟨s z t,fun e => r (e ▸ t)⟩,?_⟩
    intro e v w
    rcases List.mem_cons.mp v with rfl|t
    · exact ((w x y).2 rfl).elim
    · exact g e t (fun z q => (w z q).1)

theorem recover (u : up p) (g : monotone E good) (h : ∀ e ∈ E, full S e → keep = true)
    (m : maximal (capped p k good) S) :
    S ∈ (masks keep E).map (kernel p k) := by
  obtain ⟨U,d,s,t⟩ := cover h
  have i : sub (kernel p k U) U := fun x ⟨_,a,b,_⟩ => a x b
  have pos : ∀ x, kernel p k U x → k ≤ p (kernel p k U) x := by
    rintro x ⟨T,a,b,c⟩
    exact Nat.le_trans (c x b) (u T _ (fun y f => ⟨T,a,f,c⟩) x)
  have ok : good (kernel p k U) :=
    g S _ m.1.1 (fun e v w => t e v (fun x a => i x (w x a)))
  have l : sub S (kernel p k U) := fun _ b => ⟨_,s,b,m.1.2⟩
  exact List.mem_map.mpr ⟨U,d,antisym (m.2 _ ⟨ok,pos⟩ l) l⟩

theorem size (keep : Bool) (E : Edges V) (a : Nat) (h : ∀ e ∈ E, e.length ≤ a) :
    (masks keep E).length ≤ (a + keep.toNat)^E.length := by
  induction E with
  | nil => simp [masks]
  | cons e l ih =>
    have x := h e (by simp)
    have y := ih (fun f m => h f (List.mem_cons_of_mem _ m))
    have z : ∀ L : List (SetOf V), (L.flatMap fun U =>
        (if keep then [U] else []) ++ e.map (drop U)).length ≤ L.length * (a + keep.toNat) := by
      intro L
      induction L with
      | nil => simp
      | cons b c step =>
        rw [List.flatMap_cons,List.length_append,List.length_append,List.length_map,
          List.length_cons,Nat.succ_mul]
        cases keep <;> simp only [Bool.toNat_true,Bool.toNat_false,if_true,
          Bool.false_eq_true,if_false,List.length_nil,List.length_cons] at * <;> omega
    rw [List.length_cons,Nat.pow_succ]
    exact Nat.le_trans (z _) (Nat.mul_le_mul_right _ y)

theorem bound {X : Type} {L M : List X} (h : L.Nodup) (q : ∀ x ∈ L, x ∈ M) :
    L.length ≤ M.length := by
  induction L generalizing M with
  | nil => simp
  | cons x l ih =>
    obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp (q x (by simp))
    obtain ⟨d,n⟩ := List.nodup_cons.mp h
    have u : l.length ≤ (A ++ B).length := by
      apply ih n
      intro y t
      have m := q y (List.mem_cons_of_mem _ t)
      have ne : y ≠ x := fun e => d (e ▸ t)
      simpa [ne] using m
    simp at u ⊢
    omega

theorem capacity (u : up p) (g : monotone E good)
    (choice : ∀ T, good T → ∀ e ∈ E, full T e → keep = true)
    (a : Nat) (h : ∀ e ∈ E, e.length ≤ a) (L : List (SetOf V)) (d : L.Nodup)
    (t : ∀ S ∈ L, maximal (capped p k good) S) :
    L.length ≤ (a + keep.toNat)^E.length := by
  have b := bound d (fun S v => recover u g (choice _ (t S v).1.1) (t S v))
  rw [List.length_map] at b
  exact Nat.le_trans b (size _ _ _ h)
end SignedBudget
