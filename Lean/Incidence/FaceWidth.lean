import FaceRecode

namespace FaceWidth
open DeltaFamily FaceAnchor FaceBranch FaceProduct FaceCount FaceLink Cone
open Mass (num)
variable {V : Type} {P : Family V} {D : List V} {E X : SetOf V}
  {p w m d r s k : Nat} {G : V → V → Prop}

/-- At fixed arity the width promise can be checked on at most p external
    vertices at a time. The test uses only physical feasibility. -/
theorem test (g : Ground D) (u : FaceShadow.uniform D p P) (hp : 1 ≤ p) (hw : 1 ≤ w) :
    bounded D w (link P E) ↔
      ∀ X, away E X → num D X ≤ p → ¬P (union E X) →
        ∃ Y, num D Y ≤ w ∧ sub Y X ∧ ¬P (union E Y) := by
  constructor
  · intro h X a _ n
    obtain ⟨Y,l,i,b⟩ := h X (fun f => n f.2)
    exact ⟨Y,l,i,fun t => b ⟨fun _ j => a _ (i _ j),t⟩⟩
  intro t X n
  by_cases a : away E X
  · obtain ⟨Y,l,i,b⟩ := FaceLink.width g (FaceShadow.her u) (boundedOfUniform u) hp X n
    have y : away E Y := fun _ j => a _ (i _ j)
    obtain ⟨Z,z,j,f⟩ := t Y y l (fun v => b ⟨y,v⟩)
    exact ⟨Z,z,comp j i,fun v => f v.2⟩
  obtain ⟨x,h⟩ := Classical.not_forall.mp a
  obtain ⟨i,l⟩ := Classical.not_imp.mp h
  let O := fun _ : V => False
  have z : num D O=0 := by simp [num,MoonBound.inside,O]
  exact ⟨put O x,by rw [plus g O (fun j => j.elim : ¬O x),z]; exact hw,
    fun _ j => j.elim False.elim (fun r => r.symm ▸ i),fun f => l (f.1 _ (.inr rfl))⟩

theorem remove : cut P E X ↔ link P E (rest X E) := by
  have eq : union E (rest X E) = union E X := by
    apply antisym
    · exact fun _ j => j.imp_right And.left
    intro x t
    by_cases i : E x
    · exact .inl i
    exact .inr ⟨t.resolve_left i,i⟩
  unfold cut FaceLink.link
  rw [eq]
  exact ⟨fun f => ⟨fun _ u => u.2,f⟩,And.right⟩

theorem localWidth (h : bounded D w (link P E)) : bounded D w (cut P E) := by
  intro X t
  obtain ⟨Y,l,i,b⟩ := h _ (mt remove.mpr t)
  exact ⟨Y,l,fun _ j => (i _ j).1,fun f => b ⟨fun _ j => (i _ j).2,f⟩⟩

theorem localCap (g : Ground D) (a : num D E ≤ s)
    (l : limit D (s-num D E) (link P E)) : top (cut P E) D s := by
  apply FaceLink.cap g
  intro W t
  have b := l _ (remove.mp t)
  have i : num D W ≤ num D E + num D (rest W E) := by
    apply Mass.union
    intro x _ j
    by_cases y : E x
    · exact .inl y
    exact .inr ⟨j,y⟩
  omega

/-- Only the edited link needs a cap and an obstruction bound. -/
theorem three (g : Ground D) (her : hereditary P) (hw : 3 ≤ w)
    (h : bounded D w (link P E)) (l : limit D (s-num D E) (link P E))
    (a : num D E ≤ r) (rs : r ≤ s) (hk : 3 ≤ k) (change : gain P D E r s k) :
    Many (FaceRate.bound (w-1) (s-r) (r-num D E+2)) (birth P E) :=
  BlockTools.mono (fun _ t => ((FaceAnchor.births her (reflSub E)).mp t).1)
    (FaceThree.localBound g hw (restrict her) (localWidth h) (localCap g (by omega) l)
      a rs hk (preserve her (extract her change)))

theorem two (g : Ground D) (her : hereditary P) (hw : 2 ≤ w)
    (h : bounded D w (link P E)) (l : limit D (s-num D E) (link P E))
    (a : num D E ≤ r) (rs : r ≤ s) (hk : 2 ≤ k) (change : gain P D E r s k) :
    Many (rate (w-1) (r+1-num D E)) (birth P E) := by
  obtain ⟨C,⟨W,t⟩,ok,rel⟩ := preserve her (extract her change)
  have c := localCap g (by omega) l
  have m := growBounded g (restrict her) (localWidth h) c hw rs hk
    (fun _ j => (ok _ j).2) rel (reflSub E) ⟨W,t,(ok _ t).1⟩
  exact BlockTools.mono (fun _ j => birthIff.mpr
    ((maximalIff her).mp (c _ (ok _ j.1).2.1 (ok _ j.1).2.2))) m

theorem directed (g : Ground D) (cap : top (tour G) D s)
    (edit : num D E = 2) (a : 2 ≤ r) (rs : r ≤ s) (hk : 3 ≤ k)
    (change : gain (tour G) D E r s k) :
    Many (if 2 ≤ s-r ∧ r=3 then 5 else 3^(r/2)*(r%2+1)) (birth (tour G) E) := by
  have t := FaceThree.promotion g (by decide : 3 ≤ 3) FaceAnchor.down (FaceTriple.width g)
    cap (by omega) rs hk change
  rw [edit,Nat.sub_add_cancel a,FaceRate.bound,rate] at t
  exact t
end FaceWidth
