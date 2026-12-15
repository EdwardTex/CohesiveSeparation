import SpanDelta
import NetDelta

/- One fixed interval gives a hereditary family. Record the exact maximal
   interval alongside the vertex set when attributing change. -/
namespace NetSpan
open DeltaFamily SpanDelta NetDelta
variable {V : Type} {P Q : Trace V} {I J : Span} {S T : SetOf V}

def out (P Q : Trace V) (S : SetOf V) (I : Span) := top P S I ∧ ¬top Q S I
def incompatible (P Q : Trace V) (S : SetOf V) (I : Span) :=
  top P S I ∧ ¬allAt Q I S

/-- Vertex maximality persists under extension of the interval. -/
theorem extend (i : interval I) (m : maximal (allAt P I) S) :
    top P S (stretch (P S) I) := by
  obtain ⟨h,t⟩ := grow i m.1
  exact ⟨⟨t.2.1,fun U f => m.2 U (comp h f)⟩,t⟩

/-- Every direct opposite maximum used in the walk is visible globally,
    even if the interval where it was encountered was too short. -/
theorem account (i : interval I) (m : direct (allAt P I) (allAt Q I) S) :
    incompatible P Q S (stretch (P S) I) :=
  ⟨extend i m.1,fun f => m.2 (comp (grow i m.1.1).1 f)⟩

/-- A guard that blocks time extension remains a guard for supersets. -/
theorem guard (h : her P) (m : tall (P S) I) (u : sub S T) (f : allAt P I T) :
    tall (P T) I :=
  ⟨m.1,f,fun J a b => m.2.2 J a (comp b (h _ _ u))⟩

theorem longer (h : out P Q S I) (m : maximal (allAt Q I) S) :
    incompatible Q P S (stretch (Q S) I) ∧ ¬sub (stretch (Q S) I) I := by
  have i := h.1.2.1
  obtain ⟨b,t⟩ := grow i m.1
  have n : ¬sub (stretch (Q S) I) I :=
    fun d => h.2 ⟨m,(antisym b d).symm ▸ t⟩
  exact ⟨⟨extend i m,fun e => n (h.1.2.2.2 _ t.1 e b)⟩,n⟩

theorem decode (p : top P S I) (m : maximal (allAt Q I) S)
    (q : incompatible Q P S J) (b : sub I J) :
    out P Q S I ∧ J = stretch (Q S) I := by
  obtain ⟨x,l⟩ := p.2.1.1
  have a := grow p.2.1 m.1
  exact ⟨⟨p,fun t => q.2 (comp (t.2.2.2 J q.1.2.1 q.1.2.2.1 b) p.2.2.1)⟩,
    only q.1.2 a.2 ⟨x,b x l,a.1 x l⟩⟩

theorem exhaustive (p : top P S I) :
    out P Q S I ↔ change (allAt P I) (allAt Q I) S ∨
      (maximal (allAt Q I) S ∧ ∃ J, incompatible Q P S J ∧ sub I J) := by
  constructor
  · intro t
    by_cases m : maximal (allAt Q I) S
    · exact .inr ⟨m,_,(longer t m).1,(grow p.2.1 m.1).1⟩
    exact .inl ⟨p.1,m⟩
  rintro (d|⟨m,_,q,b⟩)
  · exact ⟨p,fun t => d.2 t.1⟩
  exact (decode p m q b).1
end NetSpan
