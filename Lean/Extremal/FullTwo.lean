import Tight
import Locked
open Layers Flat Pivot FivePoint MoonBound
open scoped Classical
namespace Tight
variable {V : Type} {G H : Rel V} {D : List V}
def negG (G : Rel V) : Graph V := fun x y => x ≠ y ∧ G x y ≠ true
theorem simpleNeg (s : Sym G) : Simple (negG G) :=
  ⟨fun x y h => ⟨Ne.symm h.1,by rw [s]; exact h.2⟩,fun x h => h.1 rfl⟩

theorem bridge (all : ∀ x, x ∈ D) (S : V → Prop) :
    MaxOn G D S ↔ MIS (negG G) full S := by
  constructor
  · rintro ⟨c,_,m⟩
    refine ⟨fun _ _ => trivial,fun x y a b w => w.2 (c x a y b w.1),?_⟩
    intro x _
    by_cases a : S x
    · exact .inl a
    right
    apply Classical.byContradiction; intro n
    exact a (m x (all x) fun y b ne => Classical.byContradiction fun u => n ⟨y,b,ne,u⟩)
  · rintro ⟨_,c,m⟩
    refine ⟨fun x a y b ne => Classical.byContradiction fun u => c x y a b ⟨ne,u⟩,
      fun x _ => all x,?_⟩
    intro x _ h
    rcases m x trivial with a|⟨y,p,q⟩
    · exact a
    exact (q.2 (h y p q.1)).elim

def Insert (G H : Rel V) (E : List (V × V)) :=
  (∀ e ∈ E, e.1 ≠ e.2 ∧ G e.1 e.2 = false) ∧
  ∀ x y, H x y = true ↔ G x y = true ∨ (x,y) ∈ E ∨ (y,x) ∈ E

theorem Two.edits (p : Two G H) : ∃ E, Insert G H E ∧ E.length = 2 ∧ E.Nodup := by
  obtain ⟨x,y,z,a,b,c,e,f,h⟩ := p
  refine ⟨[(x,y),(x,z)],⟨?_,?_⟩,rfl,by simp [c]⟩
  · simp [a,b,e,f]
  intro i j
  rw [h]
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  simp [and_comm,or_left_comm,or_comm,or_assoc]

theorem update {E : List (V × V)} (p : Insert G H E) :
    Updated (negG H) (negG G) E := by
  refine ⟨fun i j e => ⟨e.1,fun u => e.2 ((p.2 i j).mpr (.inl u))⟩,?_,?_⟩
  · intro e m
    exact ⟨(p.1 e m).1,fun h => h.2 ((p.2 _ _).mpr (.inr (.inl m)))⟩
  intro i j e n
  have t : H i j = true := Classical.byContradiction fun h => n ⟨e.1,h⟩
  exact ((p.2 i j).mp t).resolve_left e.2

theorem upperTwo (a : Sym G) (b : Sym H) (all : ∀ x, x ∈ D) (n : 5 ≤ D.length)
    {E : List (V × V)} (p : Insert G H E) (cost : E.length ≤ 2)
    {L : Family V} (nd : L.Nodup) (ok : ∀ S ∈ L, Change D G H S) :
    L.length ≤ 5*g (D.length-3) := by
  let f := fun S => decide (MaxOn H D S)
  rw [partition L f]
  apply EdgeBudget.twoEdges (simpleNeg b) (simpleNeg a) all n (update p) cost
  refine ⟨nd.sublist List.filter_sublist,nd.sublist List.filter_sublist,?_,?_⟩
  · intro S m
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    have w := of_decide_eq_true v
    rw [← bridge all,← bridge all]
    exact ⟨w,fun k => ok _ u ⟨fun _ => w,fun _ => k⟩⟩
  intro S m
  obtain ⟨u,v⟩ := List.mem_filter.mp m
  have w : ¬MaxOn H D S := by simpa [f] using v
  rw [← bridge all,← bridge all]
  exact ⟨Classical.byContradiction fun k => ok _ u (iff_of_false k w),w⟩

def Sharp (n : Nat) : Prop :=
  ∃ (V : Type) (D : List V) (G H : Rel V) (E : List (V×V)) (L : Family V),
    D.length = n ∧ D.Nodup ∧ (∀ x, x ∈ D) ∧ Sym G ∧ Sym H ∧
    (∀ x, G x x = false ∧ H x x = false) ∧ Insert G H E ∧ E.length = 2 ∧ E.Nodup ∧
    Frozen D G H ∧ L.Nodup ∧ (∀ S, S ∈ L ↔ Change D G H S) ∧ 3*L.length = 5*g n

theorem sharp (n : Nat) (h : 9 ≤ n) : Sharp n := by
  obtain ⟨V,D,G,H,L,k,p,f,t⟩ := lower n h
  obtain ⟨E,i,c,u⟩ := p.two.edits
  obtain ⟨a,b⟩ := p.valid G (.inl rfl)
  obtain ⟨r,s⟩ := p.valid H (.inr rfl)
  refine ⟨V,D,G,H,E,L,k,p.nd,p.all,a,r,fun x => ⟨b x,s x⟩,i,c,u,f,p.noRep,?_,?_⟩
  · intro S
    refine ⟨p.ok S,fun q => ?_⟩
    apply Classical.byContradiction
    intro m
    have w := upperTwo a r p.all (by omega) i (by omega)
      (List.nodup_cons.mpr ⟨m,p.noRep⟩) (by
        intro T j; rcases List.mem_cons.mp j with rfl|l; exact q; exact p.ok T l)
    rw [List.length_cons,k] at w; omega
  have w := plus (n-3) (by omega)
  rw [show n-3+3=n by omega] at w; omega

#print axioms sharp
#print axioms upperTwo
end Tight
