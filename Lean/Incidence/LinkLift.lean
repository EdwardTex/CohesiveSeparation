import CloneSupport

namespace LinkLift
open DeltaFamily CloneSupport
variable {V : Type} {P : Family V} {ρ : V → V} {S T : SetOf V}

def inject (ρ : V → V) (S : SetOf V) :=
  ∀ i j, S i → S j → ρ i = ρ j → i=j

def lift (P : Family V) (ρ : V → V) : Family V :=
  fun S => inject ρ S ∧ P (image ρ S)

def restrict (P : Family V) (ρ : V → V) : Family V :=
  fun T => P T ∧ ∀ i, T i → ∃ j, ρ j = i

theorem kept (w : sub S T) : sub (image ρ S) (image ρ T) := by
  rintro _ ⟨a,h,rfl⟩
  exact ⟨a,w a h,rfl⟩

theorem extend (i : inject ρ S) (s : sub (image ρ S) T)
    (on : ∀ v, T v → ∃ j, ρ j = v) :
    ∃ U, sub S U ∧ inject ρ U ∧ image ρ U = T := by
  classical
  let extra := fun x => T x ∧ ¬image ρ S x
  have choose : ∀ x : Subtype extra, ∃ j, ρ j = x.val := fun x => on _ x.property.1
  let f := fun x => Classical.choose (choose x)
  have eq : ∀ x, ρ (f x) = x.val := fun x => Classical.choose_spec (choose x)
  let U := fun a => S a ∨ ∃ x, f x = a
  refine ⟨U,fun _ h => .inl h,?_,?_⟩
  · rintro a b (h|⟨x,rfl⟩) (g|⟨y,rfl⟩) e
    · exact i _ _ h g e
    · exact (y.property.2 ⟨a,h,e.trans (eq y)⟩).elim
    · exact (x.property.2 ⟨b,g,e.symm.trans (eq x)⟩).elim
    exact congrArg f (Subtype.ext ((eq x).symm.trans (e.trans (eq y))))
  refine antisym ?_ ?_
  · rintro _ ⟨a,(h|⟨x,rfl⟩),rfl⟩
    · exact s _ ⟨a,h,rfl⟩
    rw [eq]
    exact x.property.1
  intro a h
  by_cases g : image ρ S a
  · exact kept (fun _ z => Or.inl z : sub S U) _ g
  let x : Subtype extra := ⟨a,h,g⟩
  exact ⟨f x,.inr ⟨x,rfl⟩,eq x⟩

theorem exact : maximal (lift P ρ) S ↔
    inject ρ S ∧ maximal (restrict P ρ) (image ρ S) := by
  constructor
  · rintro ⟨⟨i,h⟩,m⟩
    refine ⟨i,⟨h,fun _ ⟨j,_,e⟩ => ⟨j,e⟩⟩,?_⟩
    rintro T ⟨p,w⟩ s
    obtain ⟨U,l,u,e⟩ := extend i s w
    rw [← e] at p ⊢
    exact kept (m U ⟨u,p⟩ l)
  rintro ⟨i,⟨h,_⟩,m⟩
  refine ⟨⟨i,h⟩,?_⟩
  rintro T ⟨j,p⟩ l a g
  have r := m _ ⟨p,fun _ ⟨b,_,e⟩ => ⟨b,e⟩⟩ (kept l)
  obtain ⟨b,d,e⟩ := r _ ⟨a,g,rfl⟩
  exact j _ _ (l _ d) g e ▸ d

end LinkLift
