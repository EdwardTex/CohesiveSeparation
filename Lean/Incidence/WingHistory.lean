import TwinWingRaw

namespace WingHistory
open TwinWing ButterflyBlock BiLoss BiBoundary Cone BlockTools
variable {R C : Type} {G : Mat R C} {x : R} {y b c : C} {k : Nat}

def test (G : Mat R C) (x : R) (y : C) (k : Nat) :=
  ∃ a b, G x b ∧ G a y ∧ G a b ∧
    (¬atLevel G k x b ∨ ¬atLevel G k a y ∨ ¬atLevel G k a b)

theorem pattern (n : ¬G x y) : test G x y k ↔
    ∃ i j, G i j ∧ around (add G x y) x y i j ∧ ¬atLevel G k i j := by
  constructor
  · rintro ⟨a,b,p,q,r,z⟩
    have f : fly (add G x y) x y (a,b) :=
      ⟨fun e => n (e.symm ▸ q),fun e => n (e.symm ▸ p),.inl p,.inl q,.inl r⟩
    rcases z with d|d|d
    · exact ⟨x,b,p,⟨a,b,f,.inl rfl,.inr rfl⟩,d⟩
    · exact ⟨a,y,q,⟨a,b,f,.inr rfl,.inl rfl⟩,d⟩
    exact ⟨a,b,r,⟨a,b,f,.inr rfl,.inr rfl⟩,d⟩
  rintro ⟨i,j,p,⟨a,b,f,u,v⟩,z⟩
  refine ⟨a,b,f.2.2.1.resolve_right (fun h => f.2.1 h.2.symm),
    f.2.2.2.1.resolve_right (fun h => f.1 h.1.symm),
    f.2.2.2.2.resolve_right (fun h => f.1 h.1.symm),?_⟩
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact (n p).elim
  · exact .inl z
  · exact .inr (.inl z)
  exact .inr (.inr z)

theorem wide (n : ¬G x y) (t : twins (add G x y) x (k+1))
    (u : G x b) (v : G x c) (d : b ≠ c) :
    gain G x y (k+2) ↔ test G x y (k+2) := by
  rw [TwinWing.global t,pattern n]
  refine and_iff_right ?_
  have f : ∀ a, TwinWingRaw.full G x y a → ∀ j, G x j → fly (add G x y) x y (a,j) := by
    rintro a ⟨h,e⟩ j p
    have q : G a y := by rw [e]; exact .inr ⟨rfl,rfl⟩
    have r : G a j := by rw [e]; exact .inl p
    exact ⟨h.symm,fun z => n (z.symm ▸ p),.inl p,.inl q,.inl r⟩
  have s := TwinWingRaw.supply t
  have w := push (Q:=fun z : R × C => fly (add G x y) x y z ∧ z.2=b)
    (fun a => (a,b)) (by simp) (fun a h => ⟨f a h _ u,rfl⟩) s
  obtain ⟨g,p,_⟩ := s
  exact mono (fun _ z => z.elim (by rintro rfl; exact f _ (p 0) _ v) And.left)
    (addOne (g 0,c) w (fun h => d h.2.symm))

theorem narrow (n : ¬G x y) (u : G x b) (only : ∀ j, G x j → j=b) :
    Many k (fly (add G x y) x y) ↔ Many k (fun a => G a y ∧ G a b) := by
  constructor
  · refine mapMany (fun z a => z = (a,b)) ?_ (fun _ _ _ h l => h.trans l.symm)
    rintro ⟨a,j⟩ ⟨p,q,r,s,t⟩
    have e : j=b := only _ (r.resolve_right (fun h => q h.2.symm))
    subst j
    exact ⟨a,⟨s.resolve_right (fun h => p h.1.symm),t.resolve_right (fun h => p h.1.symm)⟩,rfl⟩
  exact push (fun a => (a,b)) (by simp) (fun a h =>
    ⟨fun e => n (e.symm ▸ h.1),fun e => n (e.symm ▸ u),.inl u,.inl h.1,.inl h.2⟩)

end WingHistory
