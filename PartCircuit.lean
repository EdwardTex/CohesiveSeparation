import PartOnline

/- OR nodes indexed by V. Each production e contributes a conjunction of
   two inputs. A distinguished node root has no producers in the DAG.
   One additional production, copying the output, can be switched on. -/
namespace PartCircuit
open Part SilentCore PartCore BlockTools
open PartCore.Color
open Cone (Many)
variable {V E : Type}

structure Program (V E : Type) where
  root : V
  goal : V
  dst : E → V
  src : E → Bool → V
  rank : V → Nat
  decreases : ∀ e i, rank (src e i) < rank (dst e)
  source : ∀ e, dst e ≠ root
  distinct : goal ≠ root

variable {P : Program V E} {b : Prop} {T : V → Prop}

def Eval (P : Program V E) (T : V → Prop) :=
  ∀ i, T i ↔ i = P.root ∨ ∃ e, P.dst e = i ∧ ∀ k, T (P.src e k)

def read (P : Program V E) : Option E → Bool → V
  | none => fun _ => P.goal
  | some e => P.src e

def write (P : Program V E) (b : Prop) : Option E → V → Prop
  | none, i => b ∧ i = P.root
  | some e, i => P.dst e = i

def Post (P : Program V E) (b : Prop) (U : V → Prop) :=
  ∀ i, U i → ∃ e, write P b e i ∧ ∀ k, U (read P e k)

theorem sound {U : V → Prop} (ev : Eval P T) (p : Post P b U) {i} (m : U i) :
    T i ∧ U P.root := by
  induction i using (measure P.rank).wf.induction with
  | h i ih =>
    obtain ⟨_|e,w,s⟩ := p i m
    · exact ⟨(ev i).mpr (.inl w.2),w.2 ▸ m⟩
    · change P.dst e = i at w
      subst i
      have a := fun k => ih _ (P.decreases e k) (s k)
      exact ⟨(ev _).mpr (.inr ⟨e,rfl,fun k => (a k).1⟩),(a true).2⟩

theorem cycle {U : V → Prop} (ev : Eval P T) (p : Post P b U) {i} (m : U i) :
    b ∧ T P.goal := by
  obtain ⟨_|e,w,s⟩ := p _ (sound ev p m).2
  · exact ⟨w.1,(sound ev p (s true)).1⟩
  · exact (P.source e w).elim

theorem complete (ev : Eval P T) (h : b ∧ T P.goal) : Post P b T := by
  intro i m
  rcases (ev i).mp m with rfl|⟨e,w,a⟩
  · exact ⟨none,⟨h.1,rfl⟩,fun _ => h.2⟩
  · exact ⟨some e,w,a⟩

inductive Bank (X : Type)
  | gate (i : X) | top (k : Bool) | bottom (k : Bool)

abbrev Left (E : Type) := Bank (Option E)
abbrev Right (V : Type) := Bank V
inductive Cable (V E : Type)
  | operand (e : Option E) (k : Bool)
  | bias (i : V) (k : Bool)
  | upper (i k : Bool)
  | lower (i : Bool)

def first : Cable V E → Left E
  | .operand e _ => .gate e
  | .bias .. => .top false
  | .upper i _ => .top i
  | .lower i => .bottom i
def second (P : Program V E) : Cable V E → Right V
  | .operand e k => .gate (read P e k)
  | .bias i _ => .gate i
  | .upper i _ => .top i
  | .lower i => .bottom i
def cross (P : Program V E) (b : Prop) : Left E → Right V → Prop
  | .gate e, .gate i => write P b e i
  | .top i, .top j | .bottom i, .bottom j => i ≠ j
  | .gate _, .top false | .bottom false, .gate _ => True
  | _, _ => False

inductive Point (V E : Type)
  | left (i : Left E)
  | right (j : Right V)
  | wire (z : Cable V E)
open Point

def hue : Point V E → Color
  | .left _ => A
  | .right _ => B
  | .wire _ => C

def adj (P : Program V E) (b : Prop) : Dig (Point V E)
  | .left x, .right y | .right y, .left x => cross P b x y
  | .left x, .wire z | .wire z, .left x => first z = x
  | .right y, .wire z | .wire z, .right y => second P z = y
  | _, _ => False

theorem sym : TriangleBlock.Sym (adj P b) := by
  intro x y; cases x <;> cases y <;> simp [adj]

theorem proper : Proper hue (adj P b) := by
  intro x y; cases x <;> cases y <;> simp [adj,hue]

theorem free : ∀ x y z, adj P b x y → adj P b x z → ¬adj P b y z := by
  have n : ∀ z, ¬cross P b (first z) (second P z) := by
    intro z
    cases z with
    | operand e k =>
      cases e with
      | none => simp [first,second,cross,write,read,P.distinct]
      | some e =>
        change P.dst e ≠ P.src e k
        intro h
        have a := P.decreases e k
        rw [h] at a
        omega
    | bias => simp [first,second,cross]
    | upper => simp [first,second,cross]
    | lower => simp [first,second,cross]
  intro x y z
  cases x <;> cases y <;> cases z <;> simp [adj] <;> grind

variable {S : Point V E → Prop} (h : Good hue (adj P b) high S)
section Project
include h

theorem ends {z : Cable V E} (m : S (wire z)) :
    S (left (first z)) ∧ S (right (second P z)) := by
  obtain ⟨x,a,e,d⟩ := get (pos A) (h _ m A (by simp [hue]))
  obtain ⟨y,q,f,p⟩ := get (pos B) (h _ m B (by simp [hue]))
  cases x <;> cases y <;> simp [hue,adj] at d p e f
  exact ⟨e.symm ▸ a,f.symm ▸ q⟩

theorem need {e : Option E} (m : S (left (.gate e))) (k : Bool) :
    S (right (.gate (read P e k))) := by
  suffices u : S (wire (.operand e k)) from (ends h u).2
  apply Classical.byContradiction
  intro n
  have bad : high C ≤ 1 := by
    apply single (wire (.operand e (!k))) (h _ m C (by simp [hue]))
    rintro z ⟨a,p,d⟩
    cases z <;> simp [hue,adj] at p d
    rename_i j
    cases j <;> simp [first] at p
    obtain rfl := p
    rename_i j
    cases k <;> cases j <;> simp_all
  exact (by decide : ¬high C ≤ 1) bad

theorem noBottom (i : Bool) : ¬S (left (.bottom i)) := by
  intro m
  have bad : high C ≤ 1 := by
    apply single (wire (.lower i)) (h _ m C (by simp [hue]))
    rintro z ⟨a,p,d⟩
    cases z <;> simp [hue,adj] at p d
    rename_i j
    cases j <;> simp [first] at p
    simp [p]
  exact (by decide : ¬high C ≤ 1) bad

theorem project : Post P b (fun i => S (right (.gate i))) := by
  intro i m
  obtain ⟨x,a,e,d⟩ := get (pos A) (h _ m A (by simp [hue]))
  cases x <;> simp [hue,adj] at d e
  rename_i z
  cases z with
  | gate g => exact ⟨g,e,need h a⟩
  | bottom i => exact (noBottom h i a).elim
  | top => exact e.elim
end Project

def keep (P : Program V E) (T : V → Prop) : Point V E → Prop
  | left (.gate e) => ∀ k, T (read P e k)
  | right (.gate i) => T i
  | left (.top _) | right (.top _) => True
  | left (.bottom _) | right (.bottom _) => False
  | wire (.operand e _) => ∀ k, T (read P e k)
  | wire (.bias i _) => T i
  | wire (.upper ..) => True
  | wire (.lower _) => False

theorem twice {Q : Point V E → Prop} {x y} (a : Q x) (b : Q y) (n : x ≠ y) :
    Many 2 Q := by
  refine ⟨fun i => if i.val = 0 then x else y,?_,?_⟩
  · intro i; dsimp only; split <;> assumption
  intro i j
  dsimp only; split <;> split <;> simp [n,Ne.symm n] <;> omega

theorem expand (p : Post P b T) : Good hue (adj P b) high (keep P T) := by
  rintro (x|y|z) m d n
  · cases x with
    | bottom => exact m.elim
    | gate e =>
      cases d with
      | A => exact (n rfl).elim
      | B => exact one (v:=right (.top false)) ⟨trivial,trivial,rfl⟩
      | C => exact twice (x:=wire (.operand e false)) (y:=wire (.operand e true))
                  ⟨m,rfl,rfl⟩ ⟨m,rfl,rfl⟩ (by simp)
    | top i =>
      cases d with
      | A => exact (n rfl).elim
      | B => exact one (v:=right (.top (!i))) ⟨trivial,by cases i <;> simp [adj,cross],rfl⟩
      | C => exact twice (x:=wire (.upper i false)) (y:=wire (.upper i true))
                  ⟨trivial,rfl,rfl⟩ ⟨trivial,rfl,rfl⟩ (by simp)
  · cases y with
    | bottom => exact m.elim
    | gate i =>
      cases d with
      | B => exact (n rfl).elim
      | A =>
        obtain ⟨e,w,q⟩ := p i m
        exact one (v:=left (.gate e)) ⟨q,w,rfl⟩
      | C => exact twice (x:=wire (.bias i false)) (y:=wire (.bias i true))
                  ⟨m,rfl,rfl⟩ ⟨m,rfl,rfl⟩ (by simp)
    | top i =>
      cases d with
      | B => exact (n rfl).elim
      | A => exact one (v:=left (.top (!i))) ⟨trivial,by cases i <;> simp [adj,cross],rfl⟩
      | C => exact twice (x:=wire (.upper i false)) (y:=wire (.upper i true))
                  ⟨trivial,rfl,rfl⟩ ⟨trivial,rfl,rfl⟩ (by simp)
  · cases d with
    | C => exact (n rfl).elim
    | A =>
      refine one (v:=left (first z)) ⟨?_,rfl,rfl⟩
      cases z <;> simp [keep,first] at m ⊢ <;> assumption
    | B =>
      refine one (v:=right (second P z)) ⟨?_,rfl,rfl⟩
      cases z <;> simp [keep,second] at m ⊢ <;> first | assumption | (rename_i _ k; cases k; exact m.1; exact m.2)

abbrev probe (P : Program V E) : Point V E := right (.gate P.root)
abbrev trigger (V E : Type) : Point V E := left (.gate none)

theorem signal (ev : Eval P T) : core hue (adj P b) high (probe P) ↔ b ∧ T P.goal := by
  constructor
  · rintro ⟨S,m,g⟩
    exact cycle ev (project g) (i:=P.root) m
  · intro a
    exact ⟨_,(ev _).mpr (.inl rfl),expand (complete ev a)⟩

theorem baseline (P : Program V E) (b : Prop) (x : Point V E) :
    core hue (adj P b) low x := by
  refine ⟨fun _ => True,trivial,?_⟩
  rintro (i|i|z) _ d n
  · cases d with
    | A => exact (n rfl).elim
    | B =>
      cases i with
      | gate => exact one (v:=right (.top false)) ⟨trivial,trivial,rfl⟩
      | top i => exact one (v:=right (.top (!i))) ⟨trivial,by cases i <;> simp [adj,cross],rfl⟩
      | bottom i => exact one (v:=right (.bottom (!i))) ⟨trivial,by cases i <;> simp [adj,cross],rfl⟩
    | C =>
      cases i with
      | gate e => exact one (v:=wire (.operand e false)) ⟨trivial,rfl,rfl⟩
      | top i => exact one (v:=wire (.upper i false)) ⟨trivial,rfl,rfl⟩
      | bottom i => exact one (v:=wire (.lower i)) ⟨trivial,rfl,rfl⟩
  · cases d with
    | B => exact (n rfl).elim
    | A =>
      cases i with
      | gate => exact one (v:=left (.bottom false)) ⟨trivial,trivial,rfl⟩
      | top i => exact one (v:=left (.top (!i))) ⟨trivial,by cases i <;> simp [adj,cross],rfl⟩
      | bottom i => exact one (v:=left (.bottom (!i))) ⟨trivial,by cases i <;> simp [adj,cross],rfl⟩
    | C =>
      cases i with
      | gate i => exact one (v:=wire (.bias i false)) ⟨trivial,rfl,rfl⟩
      | top i => exact one (v:=wire (.upper i false)) ⟨trivial,rfl,rfl⟩
      | bottom i => exact one (v:=wire (.lower i)) ⟨trivial,rfl,rfl⟩
  · cases d with
    | A => exact one (v:=left (first z)) ⟨trivial,rfl,rfl⟩
    | B => exact one (v:=right (second P z)) ⟨trivial,rfl,rfl⟩
    | C => exact (n rfl).elim

theorem edit (P : Program V E) (x y : Point V E) :
    adj P True x y ↔ adj P False x y ∨ (x = trigger V E ∧ y = probe P) ∨
      (x = probe P ∧ y = trigger V E) := by
  rcases x with ((_ | _ | _)|(_ | _ | _)|_) <;>
    rcases y with ((_ | _ | _)|(_ | _ | _)|_) <;> simp [adj,cross,trigger,probe]
  all_goals rename_i i j
  all_goals first | (cases i <;> simp [write]) | (cases j <;> simp [write])
  all_goals cases j <;> rfl

theorem mono (P : Program V E) (x y : Point V E) :
    adj P False x y → adj P True x y :=
  fun e => (edit _ _ _).mpr (.inl e)

theorem unchanged (ev : Eval P T) (no : ¬T P.goal)
    {t : Color → Nat} (pt : Positive t) (x : Point V E) :
    core hue (adj P True) t x ↔ core hue (adj P False) t x := by
  constructor
  · rintro ⟨S,m,g⟩
    by_cases r : S (probe P)
    · have q := g _ r C (by simp [probe,hue])
      obtain ⟨y,z,ey,d⟩ := get (pt _) q
      cases y <;> simp [hue] at d
      rename_i w
      by_cases h2 : 2 ≤ t C
      · have h : Good hue (adj P True) high S := by
          intro i a k n
          apply weaken _ (g _ a _ n)
          cases k
          · exact pt _
          · exact pt _
          · exact h2
        exact (no ((signal ev).mp ⟨S,r,h⟩).2).elim
      have a : t A ≤ 1 := by
        apply single (left (first w)) (g _ z A (by simp [hue]))
        rintro u ⟨_,e,c⟩
        cases u <;> simp [hue,adj] at e c ⊢
        exact e.symm
      have b : t B ≤ 1 := by
        apply single (right (second P w)) (g _ z B (by simp [hue]))
        rintro u ⟨_,e,c⟩
        cases u <;> simp [hue,adj] at e c ⊢
        exact e.symm
      have eq : t = low := by
        funext k
        have := pt k
        cases k <;> simp [low] <;> omega
      rw [eq]
      exact baseline _ _ _
    refine ⟨S,m,?_⟩
    intro i a k n
    apply BlockTools.mono _ (g _ a _ n)
    rintro j ⟨p,e,l⟩
    refine ⟨p,?_,l⟩
    rcases (edit _ _ _).mp e with w|⟨_,f⟩|⟨f,_⟩
    · exact w
    · exact (r (f ▸ p)).elim
    · exact (r (f ▸ a)).elim
  · rintro ⟨S,m,g⟩
    exact ⟨S,m,fun i a k n => BlockTools.mono
      (fun j y => ⟨y.1,mono P _ _ y.2.1,y.2.2⟩) (g _ a _ n)⟩

theorem flag (ev : Eval P T) :
    (¬∀ t, Positive t → ∀ x, core hue (adj P True) t x ↔ core hue (adj P False) t x)
    ↔ T P.goal := by
  constructor
  · exact fun h => Classical.byContradiction fun n => h (fun _ => unchanged ev n)
  intro y all
  exact ((signal ev).mp ((all high pos _).mp ((signal ev).mpr ⟨trivial,y⟩))).1

open PartCone (host shade hub port)
open PartOnline (target targetPos parts four)
abbrev H (P : Program V E) := adj P True
abbrev cone (P : Program V E) (b : Prop) := host hue (H P) (adj P b)

theorem sub (P : Program V E) (b : Prop) :
    ∀ x y, adj P b x y → H P x y := by
  by_cases p : b
  · rw [show b = True from propext (iff_true_intro p)]
    exact fun _ _ e => e
  · rw [show b = False from propext (iff_false_intro p)]
    exact mono _

theorem edgeSignal (ev : Eval P T) :
    truss (shade hue (H P)) (cone P b) target
      (hub hue (H P)) (port hue (H P) (probe P)) ↔ b ∧ T P.goal := by
  rw [cone,PartCone.labels parts four (PartCone.free parts free) sym proper (sub P b) targetPos]
  have le : PartBlock.fits target := by rintro (_|(_|_|_)) <;> decide
  exact (and_iff_right le).trans (signal ev)

theorem edgeFlag (ev : Eval P T) :
    (¬∀ t, Positive t → ∀ x y, cone P False x y → cone P True x y →
      (truss (shade hue (H P)) (cone P True) t x y ↔
        truss (shade hue (H P)) (cone P False) t x y)) ↔ T P.goal := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro t pt x y l r
    rw [cone,cone,PartCone.labels parts four (PartCone.free parts free) sym proper (sub P True) pt,
       PartCone.labels parts four (PartCone.free parts free) sym proper (sub P False) pt]
    exact and_congr_right fun _ =>
      PartCone.common r l (unchanged ev no (fun c => pt (some c)))
  intro y all
  exact ((edgeSignal ev).mp
    ((all target targetPos (hub hue (H P)) (port hue (H P) (probe P)) trivial trivial).mp
      ((edgeSignal ev).mpr ⟨trivial,y⟩))).1
end PartCircuit
