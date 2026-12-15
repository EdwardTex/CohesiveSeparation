import FaceComplete

namespace FaceSpread
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceSlice FaceMass FaceFront Cone
open FaceCube (used)
open FaceBlocks (nil)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {F C : Family V} {X : SetOf V}
  {d q a k w : Nat}

theorem sameFree (C : Family V) : free C (nil V) = used C := by
  funext x; simp [free,rest,nil]

theorem rows (s : Node D C (nil V) d q k) (W) (t : C W) :
    layer D (used C) (d+q) W :=
  ⟨fun _ i => ⟨_,t,i⟩,by have := (s.len _ t).2; rwa [FaceBlocks.zero,Nat.zero_add] at this⟩

/-- Below the cost of one more point the active ground size is forced. -/
theorem supportSize (o : Ground Ω) (s : Node D C (nil V) (d+1) q k)
    (h : bin (q+a-1) q < k)
    (small : num Ω C*(d+1+q) < (d+1+q+a+1)*budget a q k d) :
    num D (used C)=d+1+q+a := by
  have l := vertices s h
  have u := pay Ω s (fun _ i => recurrence o (shrink s i) h)
  rw [sameFree] at l u
  exact Nat.le_antisymm (Nat.le_of_not_gt fun n =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ n) u) small) l

theorem dense (s : Node D C (nil V) d q k) (h : bin (q+a-1) q < k)
    (n : num D (used C)=d+q+a) (i : sub X (used C)) (le : num D X ≤ d+1) : occurs C X := by
  have g := s.sup.g
  apply Classical.byContradiction
  intro bad
  obtain ⟨Y,j,t⟩ := FaceCritical.minimalIn g bad
  have y : ∃ x, Y x := by
    obtain ⟨W,b⟩ := s.sup.ne
    apply Classical.byContradiction
    exact fun z => t.1 ⟨_,b,fun _ v => (z ⟨_,v⟩).elim⟩
  obtain ⟨x,b⟩ := y
  obtain ⟨W,v,r⟩ := t.2 x b
  have m := FaceRows.minus g b
  have l := Mass.mono D (fun y _ => j y)
  obtain ⟨Z,u,z,e⟩ := fill g (r:=d) r (by omega) (by rw [(rows s _ v).2]; omega)
  have alt (T) (c : C T) (p : sub Z T) : ¬T x := fun f =>
    t.1 ⟨_,c,fun y a => by
      by_cases k : y=x
      · exact k.symm ▸ f
      exact p _ (u _ ⟨a,k⟩)⟩
  have ix := i _ (j _ b)
  have zn : sub Z (drop (used C) x) :=
    fun _ a => ⟨⟨_,v,z _ a⟩,fun f => alt _ v z (f ▸ z _ a)⟩
  have c := s.sup.rows Z ⟨_,v,z⟩ (Nat.le_of_eq e)
  have h' := FaceSlice.upper (FaceComplete.extensions g (q:=q) zn e).2
    (BlockTools.mono (fun _ p => ⟨⟨fun _ a => ⟨⟨_,p.1,a⟩,fun f => alt _ p.1 p.2 (f ▸ a)⟩,
      (rows s _ p.1).2⟩,p.2⟩) c)
  have u' := FaceRows.minus g ix
  rw [show num D (drop (used C) x)-d=q+a-1 by omega] at h'
  omega

theorem complete (o : Ground Ω) (s : Node D C (nil V) (d+1) q k)
    (h : bin (q+a-1) q < k) (l : bin (q+a) q ≤ k)
    (small : num Ω C ≤ bin (d+1+q+a) (d+1+q)) :
    num D (used C)=d+1+q+a ∧ C=layer D (used C) (d+1+q) := by
  have y := pay Ω s (fun _ i => FaceFront.full o (shrink s i) h l)
  rw [sameFree] at y
  have b := Nat.le_trans y (Nat.mul_le_mul_right _ small)
  rw [show d+1+q=d+q+1 by omega,FaceFront.shift] at b
  have hi := Nat.le_of_mul_le_mul_right b (FaceSlice.pos (by omega))
  have lo := vertices s h
  rw [sameFree] at lo
  have z : num D (used C)=d+1+q+a := by omega
  have c := count s.sup.g (used C) (d+1+q)
  rw [z] at c
  exact ⟨z,tight c.2 (rows s) ((many o).mpr (FaceFront.full o s h l))⟩

theorem conflict (g : Ground D) (her : hereditary F) (lim : limit D (d+q) F)
    (ha : 0 < a) (v : num D X=d+q+a) (i : sub (layer D X (d+q)) F)
    (wth : bounded D w F) : d+q+1 ≤ w := by
  obtain ⟨Y,_,b,n⟩ := fill g (A:=nil _) (B:=X) (r:=d+q+1) (fun _ f => f.elim)
    (by rw [FaceBlocks.zero]; omega) (by omega)
  obtain ⟨Z,l,t,p⟩ := wth Y (fun j => by have := lim _ j; omega)
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨T,r,u,e⟩ := fill g (r:=d+q) (comp t b) (by omega) (by omega)
  exact p (her _ _ r (i T ⟨u,e⟩))
end FaceSpread
