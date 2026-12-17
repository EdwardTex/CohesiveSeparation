import MaskedTree
import OverlapCharge

/- Pay once per masked obstruction. A restored vertex not charged to
   an independent trace is the unique omission on some such obstruction. -/
namespace MaskWeight
open DeltaFamily RankJoin RankCharge NetDelta LinkWalk EditPacking OverlapRepair
open Classical
noncomputable section
variable {V : Type} {P Q : Family V} {A X Y : SetOf V} {J D E : List V}
  {B : V → List (List V)} {r h : Nat}

def cost : List (List V) → Nat
  | [] => 1
  | e::L => e.length * cost L

def explained (L : List (List V)) (X : SetOf V) (v : V) :=
  ∃ e ∈ L, ∀ x ∈ e, ¬X x → x = v

def residual (P Q : Family V) (A : SetOf V) (J : List V) : Family V :=
  fun e => MaskedTree.traces Q A J e ∧ avoids P e

def covers (P Q : Family V) (B : V → List (List V)) :=
  ∀ e, P e → avoids Q e → ∀ f, Q f → sub e f → ∀ j, f j → ¬e j →
    ∃ L ∈ B j, pts L = e

theorem restore (cov : covers P Q B) (a : avoids Q A)
    (dom : sub X A) (out : ∀ j ∈ J, ¬A j)
    (v j : V) (u : A v) (n : ¬avoids Q (union (put X v) (pts J)))
    (add : avoids Q (union (put X v) (pts (J.erase j))))
    (ok : avoids (residual P Q A J) (put X v)) :
    explained (B j) X v := by
  have ex : ∃ f, Q f ∧ sub f (union (put X v) (pts J)) :=
    Classical.byContradiction fun k => n fun f g s => k ⟨f,g,s⟩
  obtain ⟨f,g,s⟩ := ex
  have fj : f j := Classical.byContradiction fun m => add f g fun x hx =>
    (s x hx).imp_right fun y =>
      (List.mem_erase_of_ne (show x ≠ j from fun p => m (p ▸ hx))).mpr y
  have oj : ¬A j := out j (Classical.byContradiction fun miss =>
    add f g fun x hx => (s x hx).imp_right fun y =>
      (List.mem_erase_of_ne (show x ≠ j from fun p => miss (p ▸ y))).mpr y)
  let R := fun x => f x ∧ A x
  have t : MaskedTree.traces Q A J R :=
    ⟨f,g,fun x hx => (s x hx).imp_left fun i =>
       i.elim (dom x) (fun p => p.symm ▸ u),rfl⟩
  have l : sub R (put X v) := fun x hx =>
    (s x hx.1).resolve_right (fun m => out x m hx.2)
  have ex' : ∃ e, P e ∧ sub e R :=
    Classical.byContradiction fun m => ok R ⟨t,fun e p k => m ⟨e,p,k⟩⟩ l
  obtain ⟨e,p,k⟩ := ex'
  obtain ⟨L,h,w⟩ := cov e p (downward Q _ _ (fun x hx => (k x hx).2) a) f g
    (fun x hx => (k x hx).1) j fj (fun x => oj (k _ x).2)
  exact ⟨L,h,fun x hx no => (l x (k x (w ▸ (show pts L x from hx)))).resolve_left no⟩

theorem compress (p : hereditary P) (w : rank P r) (pos : 0 < r) (h : Nat)
    (L : List (List V)) (bad : ∀ e ∈ L, ¬P (pts e)) (A : SetOf V) :
    ∃ F : List (SetOf V), F.length ≤ cost L * r^h ∧
      ∀ X, inside P A X → (∃ E : List V, E.length ≤ h ∧
        ∀ v, A v → ¬X v → v ∈ E ∨ explained L X v) → X ∈ F := by
  induction L generalizing A with
  | nil =>
    obtain ⟨F,g,t⟩ := OverlapCharge.listBound p w pos h A
    refine ⟨F,by simpa [cost] using g,?_⟩
    rintro X m ⟨L,b,f⟩
    exact t X m ⟨L,b,fun v a x => by simpa [explained] using f v a x⟩
  | cons e L ih =>
    have k := ih (fun x hx => bad x (by simp [hx]))
    let G := fun x => Classical.choose (k (drop A x))
    refine ⟨e.flatMap G,?_,?_⟩
    · rw [cost,Nat.mul_assoc]
      exact upper G (fun x _ => (Classical.choose_spec (k (drop A x))).1)
    rintro X m ⟨Z,hz,s⟩
    have ex : ∃ x ∈ e, ¬X x := Classical.byContradiction fun u =>
      bad e (by simp) (p _ _ (fun x g => Classical.byContradiction
        fun y => u ⟨x,g,y⟩) m.1.1)
    obtain ⟨x,hx,n⟩ := ex
    apply List.mem_flatMap.mpr
    refine ⟨x,hx,(Classical.choose_spec (k (drop A x))).2 X ?_ ⟨Z,hz,?_⟩⟩
    · exact ⟨⟨m.1.1,fun z l => ⟨m.1.2 z l,fun g => n (g ▸ l)⟩⟩,
        fun U j => m.2 U ⟨j.1,fun _ f => (j.2 _ f).1⟩⟩
    intro v g y
    rcases s v g.1 y with a|⟨f,hf,b⟩
    · exact .inl a
    rcases List.mem_cons.mp hf with rfl|i
    · exact (g.2 (b x hx n).symm).elim
    exact .inr ⟨f,i,b⟩

theorem project (cov : covers P Q B) (a : avoids Q A)
    (all : ∀ v, v ∈ D) (m : inside (avoids P) A X)
    (t : shore (avoids Q) A (pts J) X) (w : rank (avoids Q) (r+1))
    (nd : J.Nodup) (out : ∀ j ∈ J, ¬A j)
    (irred : ∀ j ∈ J, ¬shore (avoids Q) A (pts (J.erase j)) X)
    (few : ∀ v, A v → ¬X v → ¬avoids (residual P Q A J) (put X v) → v ∈ E)
    (budget : E.length * r < J.length * (h+1)) :
    ∃ j ∈ J, ∃ U, direct (avoids Q) (avoids P) U ∧ inside (avoids P) (meet U A) X ∧
      ∃ Z : List V, Z.length ≤ h ∧ ∀ v, meet U A v → ¬X v → v ∈ Z ∨ explained (B j) X v := by
  have q := downward Q
  obtain ⟨f,b,g⟩ := OverlapCharge.blockers q w t
  obtain ⟨j,hj,k⟩ := OverlapCharge.light f nd b budget
  obtain ⟨Y,u,y⟩ := RankJoin.extend q all
    (q _ _ (fun _ z => z.imp_right fun l => List.mem_of_mem_erase l) t.1.1) m.1.2
    (J:=pts (J.erase j))
  obtain ⟨U,i,e⟩ := RankJoin.lift q all u
  have z : ¬avoids P U := by
    intro valid
    have c : avoids P Y := downward P _ _ (fun _ l => (show meet U A _ from e ▸ l).1) valid
    have eq := antisym y (m.2 _ ⟨c,u.1.2⟩ y)
    exact irred j hj (eq.symm ▸ u)
  refine ⟨j,hj,U,⟨i,z⟩,?_,?_⟩ <;> rw [←e]
  · exact ⟨⟨m.1.1,y⟩,fun L l s => m.2 L ⟨l.1,comp l.2 u.1.2⟩ s⟩
  refine ⟨_,k,?_⟩
  intro v hv no
  have va := u.1.2 v hv
  have add : avoids Q (union (put X v) (pts (J.erase j))) :=
    q _ _ (fun l r => r.imp_left fun t => t.elim (y l) (fun p => p.symm ▸ hv)) u.1.1
  by_cases ok : avoids (residual P Q A J) (put X v)
  · refine .inr (restore cov a m.1.2 out v j va ?_ add ok)
    intro l
    exact no (t.2 _ ⟨l,fun x s => s.elim (m.1.2 x)
      (fun p => p.symm ▸ va)⟩ (fun _ p => .inl p) v (.inr rfl))
  exact .inl (picked.mpr ⟨few v va no ok,g v va no j add⟩)

end
end MaskWeight
