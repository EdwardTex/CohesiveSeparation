import TwoBirthOnline
import WordStream

/- Compile exactly one possible arc per slot. Only the enable bit
   depends on the current pair. No DAG search occurs in the driver. -/
namespace WordRAM
open Online Online.Site SilentCore
variable {d w : Nat}
abbrev InputBits (d : Nat) := (Idx d → Bool) × (Idx d → Bool)
def vec (b : Idx d → Bool) : Vec d := fun i => b i = true
abbrev snap (M : Matrix d) (x : InputBits d) := frame M (vec x.1) (vec x.2)
abbrev hit (M : Matrix d) (x : InputBits d) := yes M (vec x.1) (vec x.2)
noncomputable def answer (M : Matrix d) (x : InputBits d) := bit M (vec x.1,vec x.2)
theorem target (M : Matrix d) (x : InputBits d) : answer M x = true ↔ hit M x := by
  simp [answer,bit,hit]

def ends (d p : Nat) : Site d × Site d :=
  if a : p < d+1 then (input ⟨p,a⟩, Site.row ⟨p,a⟩ 0)
  else if b : p < slots d then
    let j : Idx d := ⟨p-(d+1),by unfold slots at b; omega⟩
    (col j (Fin.last d),output j)
  else (sink d,source d)

def enabled (x : InputBits d) (p : Nat) : Bool :=
  if a : p < d+1 then x.1 ⟨p,a⟩
  else if b : p < slots d then x.2 ⟨p-(d+1),by unfold slots at b; omega⟩
  else true

theorem backBit (x : InputBits d) : enabled x (slots d) = true := by
  simp [enabled,slots,show ¬ 2*(d+1) < d+1 by omega]

theorem switch (x : InputBits d) {p : Nat} (l : p < slots d) (i j : Site d) :
    Switch (vec x.1) (vec x.2) p i j ↔
      enabled x p = true ∧ i = (ends d p).1 ∧ j = (ends d p).2 := by
  unfold enabled ends Switch vec
  by_cases a : p < d+1
  · simp only [dif_pos a]
    constructor
    · rintro (⟨k,u,e,rfl,rfl⟩|⟨k,_,e,_⟩)
      · have eq : k = ⟨p,a⟩ := Fin.ext e
        subst k
        exact ⟨u,rfl,rfl⟩
      · omega
    · rintro ⟨h,rfl,rfl⟩
      exact .inl ⟨_,h,rfl,rfl,rfl⟩
  · simp only [dif_neg a,dif_pos l]
    constructor
    · rintro (⟨k,_,e,_⟩|⟨k,u,e,rfl,rfl⟩)
      · omega
      · have bd : p-(d+1) < d+1 := by unfold slots at l; omega
        have eq : k = (⟨p-(d+1),bd⟩ : Idx d) := Fin.ext (by simp; omega)
        subst k
        exact ⟨u,rfl,rfl⟩
    · rintro ⟨h,rfl,rfl⟩
      right
      exact ⟨_,h,by simp; omega,rfl,rfl⟩

theorem absent (M : Matrix d) (x : InputBits d) {p : Nat} (l : p ≤ slots d) :
    ¬snap M x p (ends d p).1 (ends d p).2 := by
  simp only [snap,frame,if_pos l]
  by_cases eq : p = slots d
  · subst p
    simp only [ends,dif_neg (show ¬ slots d < d+1 by unfold slots; omega),
      dif_neg (Nat.lt_irrefl _),lastStage]
    exact noOut _
  · have t : p < slots d := by omega
    unfold ends
    by_cases a : p < d+1
    · simp only [dif_pos a]
      intro h
      cases h with
      | enter _ u => exact (Nat.lt_irrefl _) u.2
    · simp only [dif_neg a,dif_pos t]
      intro h
      cases h with
      | leave _ u =>
        have e := u.2
        simp at e
        omega

theorem scheduled (M : Matrix d) (x : InputBits d) {p : Nat} (l : p ≤ slots d) :
    snap M x (p+1) = if enabled x p then
      back (snap M x p) (ends d p).2 (ends d p).1 else snap M x p := by
  by_cases eq : p = slots d
  · subst p
    simp [snap,frame,backBit,lastStage,final,ends,Nat.not_succ_le_self,
      show ¬slots d < d+1 by unfold slots; omega]
  · have t : p < slots d := by omega
    simp only [snap,frame,if_pos l,if_pos (show p+1 ≤ slots d by omega)]
    funext a b
    cases z : enabled x p <;> simp [switches,switch x t,z,back]

/- The same preprocessed key is legal in all four layouts. -/
def key (M : Matrix d) (p : Nat) (l : p ≤ slots d) : TwoBirthHost.Key (directed M) :=
  ⟨(lhs (ends d p).1,rhs (ends d p).2), by
    let a : InputBits d := (fun _ => true,fun _ => true)
    have on : enabled a p = true := by unfold enabled; split <;> simp [a]
    apply frameLeft M (vec a.1) (vec a.2) (p+1)
    change SilentCones.left (snap M a (p+1)) _ _
    rw [scheduled M a l,if_pos on]
    exact ((liftLeft (s:=(ends d p).2) (t:=(ends d p).1) (absent M a l)).2 _ _).mpr
      (.inr ⟨rfl,rfl⟩)⟩

theorem physical (M : Matrix d) (x : InputBits d) {p : Nat}
    (l : p ≤ slots d) (on : enabled x p = true) :
    let e := key M p l
    let A := snap M x p
    let B := snap M x (p+1)
    Adds (graph A) (graph B) e.val.1 e.val.2 ∧
    Adds (triGraph M A) (triGraph M B) (TriangleCap.port _ _ e.val.1)
      (TriangleCap.port _ _ e.val.2) ∧
    AddsCell (biGraph M A) (biGraph M B) (ButterflyCap.row _ e)
      (ButterflyCap.port _ _ e.val.2) ∧
    Adds (TwoBirthHost.host (directed M) (graph A))
      (TwoBirthHost.host (directed M) (graph B)) (TwoBirthHost.l e) (TwoBirthHost.r e) := by
  dsimp only
  rw [scheduled M x l,if_pos on]
  have a := liftArc (s:=(ends d p).2) (t:=(ends d p).1) (absent M x l)
  exact ⟨a,liftTriangle a _,liftButterfly (SilentCones.oriented _) (key M p l)
    (liftLeft (absent M x l)),TwoBirthHost.edit a⟩
end WordRAM
