import BiStreamIndex

namespace PeakClock

/- A segment of length q can be read q steps after it closes.
   Singletons are read directly from the log at closing time. -/
def ready (now l q : Nat) := l + q ≤ now ∧ (q = 1 ∨ l + q + q ≤ now)

def front (now : Nat) : Nat → Nat → Nat → Nat → Prop
  | 0, s, l, h => ready now s 1 ∧ l = s ∧ h = s+1
  | d+1, s, l, h =>
      (ready now s (2^(d+1)) ∧ l = s ∧ h = s+2^(d+1)) ∨
      (¬ready now s (2^(d+1)) ∧
        (front now d s l h ∨ front now d (s+2^d) l h))

theorem cover {now k : Nat} (d s : Nat) (lo : s < k) (hi : k ≤ s+2^d)
    (seen : k ≤ now) : ∃ l h, front now d s l h ∧ l < k ∧ k ≤ h := by
  induction d generalizing s with
  | zero =>
    simp only [Nat.pow_zero] at hi
    exact ⟨s,s+1,⟨⟨by omega,.inl rfl⟩,rfl,rfl⟩,lo,hi⟩
  | succ d ih =>
    by_cases r : ready now s (2^(d+1))
    · exact ⟨s,_,.inl ⟨r,rfl,rfl⟩,lo,hi⟩
    by_cases a : k ≤ s+2^d
    · obtain ⟨l,h,p,u,v⟩ := ih s lo a
      exact ⟨l,h,.inr ⟨r,.inl p⟩,u,v⟩
    rw [Nat.pow_succ] at hi
    obtain ⟨l,h,p,u,v⟩ := ih (s+2^d) (by omega) (by omega)
    exact ⟨l,h,.inr ⟨r,.inr p⟩,u,v⟩

theorem past {now l h : Nat} (d s : Nat) (p : front now d s l h) :
    h ≤ now ∧ ready now l (h-l) := by
  induction d generalizing s with
  | zero =>
    obtain ⟨a,rfl,rfl⟩ := p
    exact ⟨a.1,by rw [Nat.add_sub_cancel_left]; exact a⟩
  | succ d ih =>
    rcases p with ⟨a,rfl,rfl⟩|⟨_,p|p⟩
    · exact ⟨a.1,by rw [Nat.add_sub_cancel_left]; exact a⟩
    · exact ih _ p
    · exact ih _ p

def partition (d now : Nat) (fits : now ≤ 2^d) : BiStream.Partition now where
  part := front now d 0
  prior := fun _ _ p => (past _ _ p).1
  cover := fun k a b => cover d 0 a (by omega) b

theorem recent {now s l q : Nat} (old : ¬ready now s (q+q))
    (child : l = s ∨ l = s+q) : now < l + 4*q := by
  unfold ready at old
  omega

theorem firstEpoch {now d : Nat} (active : 2 * 2^d ≤ now) :
    ready now 0 (2^d) := ⟨by omega,.inr (by omega)⟩

end PeakClock
