import ForkCover
import KnownGap

namespace WindowTrace
open DeltaFamily ForkCover RankJoin
variable {V : Type} {P : Family V} {W : SetOf V} {L : List (SetOf V)}

def restricted (P : Family V) (W : SetOf V) : Family V :=
  fun A => P A ∧ sub A W

def cover (P : Family V) (L : List (SetOf V)) :=
  (∀ A ∈ L, P A) ∧ (∀ T, P T → ∃ A ∈ L, sub T A)

def facets (P : Family V) (L : List (SetOf V)) :=
  L.Nodup ∧ (∀ A ∈ L, maximal P A) ∧ (∀ T, P T → ∃ A ∈ L, sub T A)

theorem charge {A B : Type} {X : List A} {Y : List B} (R : A → B → Prop)
    (nd : X.Nodup) (hit : ∀ a ∈ X, ∃ b ∈ Y, R a b)
    (one : ∀ a ∈ X, ∀ c ∈ X, ∀ b ∈ Y, R a b → R c b → a = c) :
    X.length ≤ Y.length := by
  classical
  induction X generalizing Y with
  | nil => simp
  | cons a X ih =>
    obtain ⟨b,h,g⟩ := hit a (by simp)
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have t : X.length ≤ (Y.erase b).length := by
      refine ih d ?_ ?_
      · intro c m
        obtain ⟨v,k,u⟩ := hit c (by simp [m])
        have ne : v ≠ b := by
          intro e
          have eq := one a (by simp) c (by simp [m]) b h g (e ▸ u)
          exact n (eq.symm ▸ m)
        exact ⟨v,(List.mem_erase_of_ne ne).mpr k,u⟩
      · exact fun c m x i v k => one c (by simp [m]) x (by simp [i]) v
          (List.mem_of_mem_erase k)
    rw [List.length_erase_of_mem h] at t
    have z : 0 < Y.length := List.length_pos_of_mem h
    simp only [List.length_cons]
    omega

theorem fit {J : List (SetOf V)} (f : facets P L) (c : cover P J) :
    L.length ≤ J.length := by
  refine charge sub f.1 (fun a m => c.2 a (f.2.1 a m).1) ?_
  intro a m b i v k s t
  exact antisym (comp s ((f.2.1 b i).2 _ (c.1 _ k) t))
    (comp t ((f.2.1 a m).2 _ (c.1 _ k) s))

theorem project (h : hereditary P) (c : cover P L) (W : SetOf V) :
    cover (restricted P W) (L.map (trace W)) := by
  constructor
  · intro T m
    obtain ⟨A,a,rfl⟩ := List.mem_map.mp m
    exact ⟨h _ _ (fun _ z => z.2) (c.1 _ a),fun _ z => z.1⟩
  · intro T t
    obtain ⟨A,a,s⟩ := c.2 T t.1
    exact ⟨_,List.mem_map.mpr ⟨A,a,rfl⟩,fun x m => ⟨t.2 x m,s x m⟩⟩

theorem bound {J : List (SetOf V)} (h : hereditary P) (f : facets P L)
    (g : facets (restricted P W) J) : J.length ≤ L.length := by
  have c := project h ⟨fun a m => (f.2.1 a m).1,f.2.2⟩ W
  simpa using fit g c

-- One retained point per ordered incomparable pair suffices.
theorem choose (L T : List (SetOf V)) :
    ∃ D : List V, D.length ≤ T.length * L.length ∧
      ∀ A ∈ T, ∀ B ∈ L, sub (trace (pts D) A) B → sub A B := by
  induction T with
  | nil => exact ⟨[],by simp⟩
  | cons A T ih =>
    obtain ⟨X,i,m,g⟩ := ForkCover.separate L A
    obtain ⟨Y,j,t⟩ := ih
    refine ⟨X++Y,?_,?_⟩
    · simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    intro U u B b s
    rcases List.mem_cons.mp u with rfl|h
    · exact g B b fun x a => s x ⟨List.mem_append.mpr (.inl a),m x a⟩
    · exact t U h B b fun x a => s x ⟨List.mem_append.mpr (.inr a.1),a.2⟩

theorem certificate (h : hereditary P) (f : facets P L) :
    ∃ D : List V, D.length ≤ L.length * L.length ∧
      ∀ W, sub (pts D) W → ∀ J, facets (restricted P W) J → J.length = L.length := by
  obtain ⟨D,b,s⟩ := choose L L
  refine ⟨D,b,fun W w J g => Nat.le_antisymm (bound h f g) ?_⟩
  refine charge (fun A B => sub (trace W A) B) f.1 ?_ ?_
  · exact fun a m => g.2.2 _ ⟨h _ _ (fun _ z => z.2) (f.2.1 _ m).1,fun _ z => z.1⟩
  intro a m c i v k t u
  obtain ⟨B,n,q⟩ := f.2.2 v (g.2.1 v k).1.1
  have same : ∀ A ∈ L, sub (trace W A) v → A = B := by
    intro A l z
    have d := s A l B n fun x p => q x (z x ⟨w x p.1,p.2⟩)
    exact antisym d ((f.2.1 A l).2 _ (f.2.1 B n).1 d)
  exact (same a m t).trans (same c i u).symm

end WindowTrace
