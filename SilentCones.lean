import ButterflyCone

namespace SilentCones
open SilentCore Cone
variable {V : Type} {A : Dig V} {s t : V}

def left (A : Dig V) : Dig (Vertex V) := fun x y => x.1 = false ∧ graph A x y
theorem oriented (A : Dig V) : ButterflyCone.Oriented (left A) := by
  rintro i j ⟨p,a⟩ ⟨q,_⟩
  exact a.1 (p.trans q.symm)

theorem undirected (A : Dig V) : ButterflyCone.base (left A) = graph A := by
  funext i j
  apply propext
  change (left A i j ∨ left A j i) ↔ graph A i j
  constructor
  · exact fun p => p.elim And.right fun h => (symm _ _).mpr h.2
  · intro e
    have ne := e.1
    cases h : i.1
    · exact .inl ⟨h,e⟩
    · exact .inr ⟨by cases g : j.1 <;> simp_all,(symm _ _).mp e⟩

def triangle (A : Dig V) := host 3 (graph A) (fun _ => True)
def butterfly (A : Dig V) := ButterflyCone.host 3 (left A) (fun _ => True)
def T (A : Dig V) (x : Vertex V) := edgeAt (triangle A) 3 none (v 3 x)
def B (A : Dig V) (x : Vertex V) := ButterflyCone.member (butterfly A) x

theorem readout (A : Dig V) (x : Vertex V) :
    (T A x ↔ Core (graph A) x) ∧ (B A x ↔ Core (graph A) x) := by
  unfold T B triangle butterfly
  rw [membership,ButterflyCone.membership (oriented A),undirected,coreThree]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem query {r : V → Nat} {N : Nat} (ord : Ordered A r) (bound : ∀ j, r j < N)
    (a : Thin A) (b : Thin (rev A)) (sink : ∀ j, ¬A t j) (src : ∀ j, ¬A j s) :
    (∀ x, ¬T A x ∧ ¬B A x) ∧
    (T (back A s t) (false,s,0) ↔ Path A s t) ∧
    (B (back A s t) (false,s,0) ↔ Path A s t) ∧
    (¬Path A s t → ∀ x, ¬T (back A s t) x ∧ ¬B (back A s t) x) := by
  obtain ⟨init,test,no⟩ := SilentCore.query ord bound a b sink src
  have aux : ∀ D : Dig V, ∀ x, Two (graph D) x → ¬T D x ∧ ¬B D x :=
    fun D x h => ⟨mt (readout D x).1.mp h.2,mt (readout D x).2.mp h.2⟩
  exact ⟨fun x => aux A x (init x),(readout _ _).1.trans test,(readout _ _).2.trans test,
    fun n x => aux _ x (no n x)⟩
end SilentCones
