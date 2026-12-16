import BlendUnit

namespace BlendCover
open BlendUnit BlendScale
variable {V : Type} {A R : SetE V} {e E B : Edge V}

-- One partner drops i only. The other retains i and omits the rest
-- of the two- or three-point trace. Its outside point does not matter.
theorem short {i j : V} (a : e i) (b : e j) (bj : B j) (d : j ≠ i)
    (old : R (drop B i)) {g : Edge V} (live : R g) (keep : g i)
    (shared : ∃ t, B t ∧ t ≠ i ∧ g t)
    (miss : ∀ t, e t → B t → t ≠ i → ¬g t) : hits R e := by
  obtain ⟨t,x,y,z⟩ := shared
  exact ⟨drop B i,g,old,live,⟨j,b,bj,d⟩,⟨t,⟨x,y⟩,z⟩,⟨i,a,keep⟩,
    fun ⟨v,k,l,m⟩ => miss v k l.1 l.2 m⟩

-- A four-point trace exhausts the tested record. Opposite pairs of
-- omissions avoid all four points in the triple intersection.
theorem four {f g : Edge V} {a b c d : V}
    (cover : ∀ x, e x → x = a ∨ x = b ∨ x = c ∨ x = d)
    (left : R f) (right : R g)
    (ha : ¬f a) (hb : ¬f b) (hc : ¬g c) (hd : ¬g d)
    (u : e c ∧ f c) (v : e a ∧ g a) (s : ∃ x, f x ∧ g x) : hits R e := by
  refine ⟨f,g,left,right,⟨c,u⟩,s,⟨a,v⟩,?_⟩
  rintro ⟨x,h,p,q⟩
  rcases cover _ h with rfl|rfl|rfl|rfl
  · exact ha p
  · exact hb p
  · exact hc q
  · exact hd q

-- All backup simplices can be kept at once.
theorem certify (inside : ∀ e, R e → A e) (closed : ∀ e, R e → covered R e)
    (large : ∀ e, R e → two e B)
    (many : ∀ x y, ∃ i, E i ∧ i ≠ x ∧ i ≠ y)
    (main : ∀ i, E i → R (drop B i))
    (side : ∀ e, two e B → hits R e) : Patch (kept A) E B := by
  have h : feasible R := fun e a => ⟨closed e a,side e (large e a)⟩
  have all : ∀ e, R e → kept A e := fun _ a => ⟨R,inside,h,a⟩
  exact ⟨many,fun i a => all _ (main i a),fun e a => move all (side e a)⟩

theorem newBit {z : V} (b : B z) (eq : E = drop B z)
    (p : Patch (kept A) E B) (size : two E B) : kept (insert A E) E := by
  let L : SetE V := insert (kept A) E
  have old : ∀ e, kept A e → L e := fun _ a => .inl a
  refine ⟨L,?_,?_,.inr rfl⟩
  · rintro x (⟨M,s,_,m⟩|a)
    · exact .inl (s x m)
    · exact .inr a
  · rintro x (a|rfl)
    · exact ⟨extend old ((stable A) _ a).1,move old ((stable A) _ a).2⟩
    · refine ⟨⟨B,z,b,eq,?_⟩,move old (p.side _ size)⟩
      intro i t
      by_cases d : i = z
      · exact .inr (by rw [d,eq])
      exact old _ (p.main _ (by rw [eq]; exact ⟨t,d⟩))

end BlendCover
