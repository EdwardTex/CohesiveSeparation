import WindowBands
import FaceBranch
import HostSize

/- Capacity lower bound for layouts, without a computation conjecture. -/
namespace WindowVolume
open Online WindowBands Cone
variable {d R w : Nat} {M : Matrix d}

theorem capacity {X : Type} {t : X → Nat} {c : Nat} {m : Nat}
    (many : Many m (fun x => close w (t x) c))
    (lane : X → Fin R) (distinct : ∀ x y, t x = t y → lane x = lane y → x = y) :
    m ≤ (2*w+1)*R := by
  obtain ⟨f,u,v⟩ := many
  have near (i : Fin m) : close w (t (f i)) c := u i
  let a (i : Fin m) : Fin (2*w+1) :=
    ⟨t (f i)+w-c,by have p := near i; unfold close at p; omega⟩
  have h : Many m (fun _ : Fin (2*w+1) × Fin R => True) := by
    refine ⟨fun i => (a i,lane (f i)),fun _ => trivial,?_⟩
    intro i j e
    apply v
    apply distinct _ _ _ (congrArg Prod.snd e)
    have q : t (f i)+w-c = t (f j)+w-c := congrArg (fun p => p.1.val) e
    have s := near i
    have r := near j
    unfold close at *
    omega
  obtain ⟨xs,l,p⟩ := HostSize.prod (HostSize.fin (2*w+1)) (HostSize.fin R)
  exact Nat.le_trans (BlockTools.bound h p) l

theorem distance (t : Site d → Nat)
    (span : ∀ x y, allOn M x y → close w (t x) (t y))
    {x : Site d} (p : SilentCore.Path (Arc M (fun _ => True) (fun _ => True)) (source d) x) :
    close (rank x * w) (t x) (t (source d)) := by
  induction p with
  | refl => unfold close; omega
  | @step i j _ a ih =>
    have g := span _ _ (.inl a)
    have r := Nat.mul_le_mul_right w (show rank i + 1 ≤ rank j from order _ _ a)
    rw [Nat.succ_mul] at r
    unfold close at *
    omega

theorem necessary (t : Site d → Nat) (lane : Site d → Fin R)
    (span : ∀ x y, allOn M x y → close w (t x) (t y))
    (distinct : ∀ x y, t x = t y → lane x = lane y → x = y) :
    (d+1)*(d+1) ≤ (2*((2*(d+1))*w)+1)*R := by
  let Q (i : Idx d) (x : Site d) := ∃ j, x = Site.row i j
  have count := FaceBranch.multiply (Q:=Q) (n:=d+1) (Nat.succ_pos d)
    (fun i => ⟨Site.row i,fun j => ⟨j,rfl⟩,by simp⟩)
    (by rintro i j x ⟨a,rfl⟩ ⟨b,h⟩; exact (Site.row.inj h).1)
  apply capacity (t:=t) (c:=t (source d)) _ lane distinct
  apply BlockTools.mono _ count
  rintro _ ⟨i,j,rfl⟩
  have p : SilentCore.Path (Arc M (fun _ => True) (fun _ => True)) (source d) (Site.input i) :=
    along Site.input Arc.nextIn 0 i (Nat.zero_le _) .refl
  have q := distance t span (along (Site.row i) (Arc.nextRow i) 0 j (Nat.zero_le _)
    (.step p (.enter i trivial)))
  have le := Nat.mul_le_mul_right w
    (show rank (Site.row i j) ≤ 2*(d+1) by simp [rank]; omega)
  unfold close at *
  omega

end WindowVolume
