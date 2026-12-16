import DeltaFamily

namespace FacetPeer
open DeltaFamily
variable {V : Type} {P : Family V} {E S T : SetOf V} {x r : V}

def joinable (P : Family V) (x r : V) :=
  ∀ A, P A → A x → P (put A r)

theorem paired (her : hereditary P) (edit : E x) (ne : r ≠ x)
    (xr : joinable P x r) (rx : joinable P r x)
    (b : birth P E S) : loss P E (drop S x) := by
  obtain ⟨⟨f,m⟩,u⟩ := birthIff.mp b
  have d : sub (drop S x) S := fun _ h => h.1
  have peer : S r := m _ (xr S f (u x edit)) (fun _ h => .inl h) r (.inr rfl)
  refine (lossIff her).mpr ⟨⟨⟨her _ _ d f,fun h => (h x edit).2 rfl⟩,?_⟩,
    S,x,b,edit,rfl⟩
  intro A oldA e
  have back : sub S (put A x) := by
    intro y hy
    by_cases eq : y = x
    · exact .inr eq
    exact .inl (e y ⟨hy,eq⟩)
  have h := m _ (rx _ oldA.1 (e r ⟨peer,ne⟩)) back
  intro y hy
  refine ⟨h y (.inl hy),?_⟩
  rintro rfl
  exact oldA.2 (fun z hz => (back z (u z hz)).elim id (fun eq => eq.symm ▸ hy))

theorem injection (edit : E x) (b : birth P E S) (c : birth P E T)
    (eq : drop S x = drop T x) : S = T :=
  (unique b c edit edit eq).1

theorem other {v : V} (ne : v ≠ x) : drop S x v ↔ S v :=
  ⟨fun h => h.1,fun h => ⟨h,ne⟩⟩

end FacetPeer
