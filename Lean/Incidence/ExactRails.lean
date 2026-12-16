import ProbeCost

namespace ExactRails
open ProbeCost
variable {I : Type}

def out (f : (I → Bool → Prop) → Prop) (u : I → Bool → Prop) :=
  conflict u ∨ (full u ∧ f u)

def read (u : I → Bool → Prop) (i : I) := out (fun v => v i true) u

theorem valid (a : I → Bool) (f : (I → Bool → Prop) → Prop) :
    out f (word a) ↔ f (word a) := by
  have h : full (word a) := by intro i; simp [word]
  have n : ¬conflict (word a) := by
    rintro ⟨i,p,q⟩
    exact Bool.noConfusion (p.symm.trans q)
  simp [out,n,h]

theorem image (u : I → Bool → Prop) (g : (I → Prop) → Prop)
    (f : (I → Bool → Prop) → Prop) (lo : ¬g (fun _ => False)) (hi : g (fun _ => True))
    (h : ∀ a, f (word a) ↔ g (fun i => a i = true)) :
    out f u ↔ g (read u) := by
  by_cases c : conflict u
  · have t : read u = fun _ => True := by funext i; simp [read,out,c]
    simp [t,hi,out,c]
  by_cases p : full u
  · obtain ⟨a,rfl⟩ := assignment u p c
    have t : read (word a) = fun i => a i = true := by
      funext i
      exact propext (valid a (fun v => v i true))
    rw [t,valid,h]
  have t : read u = fun _ => False := by funext i; simp [read,out,c,p]
  simp [t,lo,out,c,p]

end ExactRails
