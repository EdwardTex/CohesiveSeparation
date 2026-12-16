import CauseClique
namespace SoloBoard
variable {p i r j s u v a b : Nat}

def cell (p i u j a : Nat) := (u + i*j) % p = a

theorem cancel (e : (u + a) % p = (u + b) % p) : a % p = b % p := by
  have h := congrArg (fun x => (x + (p-u%p)) % p) e
  simp only [Nat.mod_add_mod] at h
  by_cases t : p = 0
  · simp [t] at e ⊢
    exact e
  have l := Nat.mod_lt u (by omega : 0 < p)
  have f (z : Nat) : (u + z + (p-u%p)) % p = z % p := by
    rw [Nat.add_right_comm, ← Nat.mod_add_mod, ← Nat.mod_add_mod u p (p-u%p),
        Nat.add_sub_of_le (Nat.le_of_lt l), Nat.mod_self, Nat.zero_add]
  rwa [f,f] at h

-- Ordered row and column indices. A rectangle forces a zero product.
theorem product (ij : i ≤ r) (js : j ≤ s)
    (h : cell p i u j a) (k : cell p i u s b)
    (t : cell p r v j a) (w : cell p r v s b) :
    ((r-i)*(s-j)) % p = 0 := by
  unfold cell at *
  have e : (u + i*j + (v + r*s)) % p = (u + i*s + (v + r*j)) % p := by
    rw [Nat.add_mod, h, w, Nat.add_mod (u+i*s) (v+r*j), k, t, Nat.add_comm b a]
  have id : u + i*j + (v + r*s) = u + i*s + (v + r*j) + (r-i)*(s-j) := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ij
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le js
    simp only [Nat.add_sub_cancel_left,Nat.add_mul,Nat.mul_add]
    omega
  rw [id] at e
  exact cancel (b := 0) (by simpa using e)

-- The prime-field hypothesis is only needed for positive differences.
theorem noSquare (nz : ∀ x y : Nat, 0 < x → x < p → 0 < y → y < p → x*y%p ≠ 0)
    (ir : i < r) (rp : r < p) (js : j < s) (sp : s < p)
    (h : cell p i u j a) (k : cell p i u s b)
    (t : cell p r v j a) (w : cell p r v s b) : False :=
  nz (r-i) (s-j) (by omega) (by omega) (by omega) (by omega)
    (product (by omega) (by omega) h k t w)

theorem parallel (hu : u < p) (hv : v < p)
    (h : cell p i u j a) (k : cell p i v j a) : u = v := by
  unfold cell at *
  rw [Nat.add_comm u] at h
  rw [Nat.add_comm v] at k
  have e := cancel (h.trans k.symm)
  rwa [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] at e

theorem contact (ladder key : Nat) (l : ladder ≤ 1) (e : key ≤ 1) :
    2 ≤ ladder + key ↔ ladder = 1 ∧ key = 1 := by omega

theorem offDiagonal {K a b : Nat} (ha : a ≤ K) (hb : b ≤ K)
    (diff : (a,b) ≠ (K,K)) :
    (a ≤ K-1 ∧ b ≤ K) ∨ (a ≤ K ∧ b ≤ K-1) := by
  have h : ¬(a = K ∧ b = K) := fun m => diff (by rw [m.1,m.2])
  omega

end SoloBoard
