import FaceCube

namespace FaceDyadic
open DeltaFamily Cone FaceCount FaceBarrier FaceBranch FaceCube Mass BlockTools
variable {V : Type} {D : List V} {P : Family V} {X W E : SetOf V} {i r s k h : Nat}

def lower (k h : Nat) : Nat → Nat
  | 0 => k
  | 1 => min (2*2^h) (2*k+1)
  | i+2 => min (2^(i+2)*2^h) (2*lower k h (i+1) + lower k h i)

theorem ceiling (i : Nat) : lower k h (i+1) ≤ 2^(i+1)*2^h := by
  cases i <;> rw [lower] <;> exact Nat.min_le_left _ _

theorem saturate (lo : 2^h < k) (n : Nat) :
    lower k (h+1) (n+5) = 2^(n+5)*2^(h+1) := by
  induction n with
  | zero =>
    simp only [lower, Nat.zero_add, Nat.pow_succ', Nat.pow_zero, Nat.mul_assoc, Nat.one_mul]
    omega
  | succ n ih =>
    rw [show n+1+5 = (n+4)+2 by omega,lower,ih,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.min_eq_left (Nat.le_add_right _ _)

theorem insertBound (d : Ground D) (A : SetOf V) (x : V) :
    num D (put A x) ≤ num D A + 1 := by
  by_cases h : A x
  · have e : put A x = A := antisym
      (fun _ p => p.elim id (fun g => g.symm ▸ h)) (fun _ p => .inl p)
    rw [e]
    omega
  rw [plus d A h]
  exact Nat.le_refl _

theorem fromRows {R : Family V} (d : Ground D) (cl : ColorLayer.pairwise P) (her : hereditary P)
    (cap : top P D s) (rs : r ≤ s) (lo : 2^h < k)
    (ok : ∀ T, R T → P T ∧ num D T = s)
    (many : ∀ T Y, R T → sub Y T → sub E Y → num D Y ≤ r →
      Many (2^(r-num D Y)*k) (fun B => sub Y B ∧ R B))
    (pin : sub E X) (a : R W) (e : sub X W) (len : num D X + i = r) :
    Many (lower k (h+1) i) (tops P X) := by
  induction i using Nat.strongRecOn generalizing X W with
  | ind i ih =>
    let C := fun T => sub X T ∧ R T
    have good : ∀ T, C T → maximal P T := fun T b => cap T (ok T b.2).1 (ok T b.2).2
    have z : Many (2^i*k) C := by
      have b := many W X a e pin (by omega)
      rwa [show r-num D X = i by omega] at b
    cases i with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul] at z
      exact BlockTools.mono (fun T b => ⟨good _ b,b.1⟩) z
    | succ i =>
      by_cases hC : hit P C
      · have rd : ready P C X := by
          refine ⟨her _ _ e (ok _ a).1,?_⟩
          rintro x p y ⟨⟨T,q,t⟩,_⟩
          exact ⟨T,(ok _ q.2).1,q.1 _ p,t⟩
        have b : 2^(i+1+h)+1 ≤ 2^(i+1)*k := by
          rw [Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_left lo (Nat.pow_pos (by decide))
        have t := cube cl her d.all good hC rd (weaken b z)
        rw [Nat.add_assoc,Nat.pow_add] at t
        exact weaken (ceiling i) t
      have bad : ∃ u v, used C u ∧ used C v ∧ ¬compat P u v ∧
          ∃ T, C T ∧ ¬T u ∧ ¬T v := by
        apply Classical.byContradiction
        exact fun f => hC fun u v p q g T b => Classical.byContradiction fun no =>
          f ⟨u,v,p,q,g,T,b,fun t => no (.inl t),fun t => no (.inr t)⟩
      obtain ⟨u,v,⟨U,c,x⟩,⟨Y,g,y⟩,f,T,t,l,b⟩ := bad
      have left : Many (lower k (h+1) i) (tops P (put X u)) :=
        ih i (by omega) (fun _ j => .inl (pin _ j)) c.2 (fun _ p => p.elim (c.1 _) (fun w => w.symm ▸ x))
          (by rw [plus d X (fun j => l (t.1 _ j))]; omega)
      have right : Many (lower k (h+1) i) (tops P (put X v)) :=
        ih i (by omega) (fun _ j => .inl (pin _ j)) g.2 (fun _ p => p.elim (g.1 _) (fun w => w.symm ▸ y))
          (by rw [plus d X (fun j => b (t.1 _ j))]; omega)
      let rest := fun F => tops P X F ∧ ¬F u ∧ ¬F v
      have both : Many (2*lower k (h+1) i) (fun F => tops P X F ∧ (F u ∨ F v)) := by
        rw [Nat.two_mul]
        exact join left right (fun F p q => f ⟨_,p.1.1,p.2 _ (.inr rfl),q.2 _ (.inr rfl)⟩)
          (fun _ p => ⟨⟨p.1,fun _ j => p.2 _ (.inl j)⟩,.inl (p.2 _ (.inr rfl))⟩)
          (fun _ p => ⟨⟨p.1,fun _ j => p.2 _ (.inl j)⟩,.inr (p.2 _ (.inr rfl))⟩)
      have combine (n) (o : Many n rest) :
          Many (2*lower k (h+1) i + n) (tops P X) :=
        join both o (fun _ p q => p.2.elim q.2.1 q.2.2) (fun _ p => p.1) (fun _ p => p.1)
      cases i with
      | zero =>
        rw [lower]
        exact weaken (Nat.min_le_right _ _) (combine 1
          ⟨fun _ => T,fun _ => ⟨⟨good _ t,t.1⟩,l,b⟩,fun _ _ _ => by omega⟩)
      | succ i =>
        obtain ⟨u',j,m⟩ := force cl (good _ t) ⟨U,(ok _ c.2).1,x⟩ l
        obtain ⟨v',w,n⟩ := force cl (good _ t) ⟨Y,(ok _ g.2).1,y⟩ b
        have p : sub (put (put X u') v') T := by
          rintro z ((o|rfl)|rfl)
          · exact t.1 _ o
          · exact j
          exact w
        obtain ⟨Z,o,H,N⟩ := fill (r:=num D X+2) d p
          (by have := insertBound d X u'; have := insertBound d (put X u') v'; omega)
          (by have := (ok _ t.2).2; omega)
        have hZ := ih i (X:=Z) (by omega) (fun _ j => o _ (.inl (.inl (pin _ j)))) t.2 H (by omega)
        rw [lower]
        refine weaken (Nat.min_le_right _ _) (combine _ (BlockTools.mono ?_ hZ))
        exact fun F z => ⟨⟨z.1,fun _ h => z.2 _ (o _ (.inl (.inl h)))⟩,
          fun h => m ⟨_,z.1.1,h,z.2 _ (o _ (.inl (.inr rfl)))⟩,
          fun h => n ⟨_,z.1.1,h,z.2 _ (o _ (.inr rfl))⟩⟩

theorem growth (d : Ground D) (cl : ColorLayer.pairwise P) (her : hereditary P)
    (cap : top P D s) (rs : r ≤ s) (k2 : 2 ≤ k) (lo : 2^h < k)
    (a : active P D r s k W) (e : sub X W) (len : num D X + i = r) :
    Many (lower k (h+1) i) (tops P X) := by
  exact fromRows (R:=active P D r s k) d cl her cap rs lo
    (fun _ b => ⟨b.1,b.2.1⟩)
    (fun _ _ b j _ n => grow d rs (by omega) (by decide : 0 < 2) (binary cl cap k2) b j n)
    (reflSub X) a e len

theorem births (d : Ground D) (cl : ColorLayer.pairwise P) (her : hereditary P)
    (cap : top P D s) (rs : r ≤ s) (k2 : 2 ≤ k) (lo : 2^h < k)
    (le : num D E ≤ r) (g : gain P D E r s k) :
    Many (lower k (h+1) (r-num D E)) (birth P E) := by
  obtain ⟨W,e,a⟩ := first her g
  exact BlockTools.mono (fun _ p => birthIff.mpr p)
    (growth d cl her cap rs k2 lo a e (by omega))
end FaceDyadic
