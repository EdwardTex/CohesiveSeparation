import Faces
open Flat Layers CoreTruss Tight Faces
open scoped Classical
namespace Cascade
open Part
variable {m : Nat}
def inside (i : Part) := i=x ∨ i=q ∨ i=w ∨ i=B
def big (v : Node m) := inside v.1

theorem inClique (i j : Node m) (l : big i) (r : big j) (ne : i ≠ j) :
    graph 0 i j = true := by
  have t (a b : Part) : inside a → inside b → a ≠ b ∨ a=B → adj 0 a b = true := by
    cases a <;> cases b <;> unfold inside <;> decide +kernel
  apply Bool.and_eq_true_iff.mpr; refine ⟨t _ _ l r ?_,decide_eq_true ne⟩
  by_cases h : i.1=j.1
  · right
    by_cases e : i.1=B
    · exact e
    have w : size m i.1=1 := by
      unfold big inside at l
      rcases l with u|u|u|u <;> first | rw [u]; rfl | contradiction
    have f := one i w
    have g := one j (by rw [←h]; exact w)
    rw [h] at f; exact (ne (f.trans g.symm)).elim
  exact .inl h

theorem common (i : Node m) (a : graph 0 (rep m x) i = true)
    (b : graph 0 (rep m q) i = true) : big i := by
  have t (j : Part) : adj 0 x j = true → adj 0 q j = true → inside j := by
    cases j <;> unfold inside <;> decide +kernel
  exact t _ (Bool.and_eq_true_iff.mp a).1 (Bool.and_eq_true_iff.mp b).1

theorem twoFaces (m : Nat) :
    (∀ S, MaxOn (graph 0) (vertices m) S ∧ ¬MaxOn (graph 1) (vertices m) S ↔ S=big) ∧
    (∀ S, MaxOn (graph 1) (vertices m) S ∧ ¬MaxOn (graph 0) (vertices m) S ↔
      S=face big (rep m q)) := by
  have tx : big (rep m x) := .inl rfl
  have tq : big (rep m q) := .inr (.inl rfl)
  have c : MaxOn (graph 0) (vertices m) big := by
    refine ⟨fun _ u _ v n => inClique _ _ u v n,fun _ _ => all _,?_⟩
    intro i _ h
    by_cases a : i=rep m x
    · exact a.symm ▸ tx
    by_cases b : i=rep m q
    · exact b.symm ▸ tq
    exact common i ((sym 0 _ _).trans (h _ tx a)) ((sym 0 _ _).trans (h _ tq b))
  have lost : MaxOn (graph 1) (vertices m) (face big (rep m q)) := by
    refine ⟨?_,fun _ _ => all _,?_⟩
    · intro i a j b n
      have := ((edit m).2.2 _ _).mp (inClique _ _ a.1 b.1 n)
      unfold face at a b; grind
    intro i _ h
    by_cases hi : i=rep m x
    · subst i; exact ⟨tx,(edit m).1⟩
    let o := rep m B
    have bo : big o := .inr (.inr (.inr rfl))
    have oq : o ≠ rep m q := by intro e; have := congrArg Sigma.fst e; contradiction
    by_cases io : i=o
    · subst i; exact ⟨bo,oq⟩
    have a := (Bool.and_eq_true_iff.mp (h _ ⟨tx,(edit m).1⟩ hi)).1
    have b := (Bool.and_eq_true_iff.mp (h _ ⟨bo,oq⟩ io)).1
    have t (j : Part) : adj 1 j x = true → adj 1 j B = true → inside j ∧ j ≠ q := by
      cases j <;> unfold inside <;> decide +kernel
    obtain ⟨l,r⟩ := t i.1 a b
    exact ⟨l,fun e => r (congrArg Sigma.fst e)⟩
  have keep : ¬MaxOn (graph 1) (vertices m) (face big (rep m x)) := by
    intro h
    have e := h.2.2 (rep m s) (all _) (by
      intro i p ne
      have g : i.1 ≠ x := by
        intro v; apply p.2; rw [one i (by rw [v]; rfl),v]
      have t (j : Part) : inside j → j ≠ x → adj 1 s j = true := by
        cases j <;> unfold inside <;> decide +kernel
      exact Bool.and_eq_true_iff.mpr ⟨t i.1 p.1 g,decide_eq_true ne⟩)
    have l : inside s := e.1; simp [inside] at l
  have o := Faces.only (sym 0) all (edit m) c tx tq common
  refine ⟨fun S => (o S).1,fun S => ?_⟩
  rw [(o S).2]; grind

theorem two (m : Nat) :
    let Q := @big m
    let F := face Q (rep m q)
    [Q,F].Nodup ∧ ∀ S, S ∈ [Q,F] ↔ Change (vertices m) (graph 1) (graph 0) S := by
  dsimp only
  constructor
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true]
    refine ⟨?_,by simp⟩
    intro h
    have k : big (rep m q) := .inr (.inl rfl)
    have l := congrFun h (rep m q); rw [l] at k; exact k.2 rfl
  intro S; have a := (twoFaces m).1 S; have b := (twoFaces m).2 S
  simp only [Change,List.mem_cons,List.not_mem_nil,or_false]; grind
#print axioms two
end Cascade
