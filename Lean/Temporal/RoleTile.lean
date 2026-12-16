import Std
namespace RoleTile

-- A direction bit is read relative to the cyclic order of the parts.
def cycle (a b c : Bool) := (a == b) && (b == c)
def forward (a b : Fin 3) := a == b

theorem uniqueColor :
    ∀ a b : Fin 3, ∃ c : Fin 3, ∀ i : Fin 3,
    cycle (forward a b) (forward b i) (forward i a) = true ↔ i = c := by
  intro a b
  refine ⟨⟨(6-a.val-b.val)%3,by omega⟩,?_⟩
  intro i
  revert i
  revert b a
  decide

theorem boundary :
    ∀ d : Bool, ∃ a b : Fin 3, forward a b = d := by
  intro d
  cases d
  · exact ⟨0,1,rfl⟩
  · exact ⟨0,0,rfl⟩

def odd (a b c : Bool) := xor (xor a b) c

theorem parity :
    ∀ a b r : Bool, ∃ c : Bool, ∀ i : Bool, odd a b i = r ↔ i = c := by decide

theorem signedRow :
    ∀ row col : Bool, odd false row col = true ↔ row ≠ col := by decide

end RoleTile
