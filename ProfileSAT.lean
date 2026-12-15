import ProfileCode
import LossSAT

namespace ProfileCode
open Part ProfileLogic SilentCore
open ProfileLogic.Color
open PartCone (host hub port shade base)
open scoped Classical
variable {I J : Type} {F : LossSAT.Formula I J}

def val (b : Bool) : Value 1 := if b then 1 else 0
def bit (a : Value 1) := decide (a.val = 1)
def word (f : I → Bool) := encode (fun i => val (f i))
noncomputable def forbid (F : LossSAT.Formula I J) : Scheme I J :=
  fun j i b => if F j i (!b) then 1 else 2

theorem bijective (a : Value 1) : val (bit a) = a := by
  have h : a.val = 0 ∨ a.val = 1 := by omega
  have e : a = 0 ∨ a = 1 := h.imp Fin.ext Fin.ext
  rcases e with rfl|rfl <;> rfl

theorem unique {f g : I → Bool} (h : word f = word g) : f = g := by
  have e := anti (f:=fun i => val (f i)) (g:=fun i => val (g i))
    (fun c => Nat.le_of_eq (congrFun h c))
  funext i
  have u := congrFun e i
  cases a : f i <;> cases b : g i <;> simp [val,a,b] at u ⊢

theorem clause (f : I → Bool) (j : J) :
    below (word f) (forbid F j) ↔ ¬∃ i, F j i (f i) := by
  constructor
  · rintro h ⟨i,p⟩
    have w := h i (!(f i))
    cases q : f i <;> simp [q,word,encode,val,pair,forbid] at p w <;> simp [p] at w
  · intro h i b
    have a : ¬F j i (f i) := fun p => h ⟨i,p⟩
    cases q : f i <;> cases b <;> simp [q] at a <;>
      simp [word,encode,val,pair,forbid,q,a] <;> split <;> decide

theorem sat (f : I → Bool) :
    legal (forbid F) (fun i => val (f i)) ↔ LossSAT.Sat F f := by
  change (∀ j, ¬below (word f) (forbid F j)) ↔ _
  simp only [clause,Classical.not_not,LossSAT.Sat]

def Hit (F : LossSAT.Formula I J) (t : Level I) :=
  ∃ f, LossSAT.Sat F f ∧ t = word f

theorem solutions {t : Level I} :
    (∃ f : I → Value 1, legal (forbid F) f ∧ t = encode f) ↔ Hit F t := by
  constructor
  · rintro ⟨f,p,rfl⟩
    have e : (fun i => val (bit (f i))) = f := funext fun _ => bijective _
    exact ⟨fun i => bit (f i),(sat _).mp (by rw [e]; exact p),by unfold word; rw [e]⟩
  · rintro ⟨f,p,rfl⟩
    exact ⟨_,(sat _).mpr p,rfl⟩

theorem coreChange (i : I) {t : Level I} (p : Positive t) (x : Node I J 1) :
    (member 1 (forbid F) True t x ∧ ¬member 1 (forbid F) False t x) ↔
    x = probe I J 1 ∧ Hit F t := by
  rw [change i p,solutions]

noncomputable abbrev candidate (F : LossSAT.Formula I J) := graph 1 (forbid F) True
abbrev Device (F : LossSAT.Formula I J) :=
  PartCone.Point (color I J 1) (candidate F)
noncomputable abbrev physical (F : LossSAT.Formula I J) (b : Prop) :=
  host (color I J 1) (candidate F) (graph 1 (forbid F) b)
noncomputable abbrev probeHub (F : LossSAT.Formula I J) :=
  hub (color I J 1) (candidate F)
noncomputable abbrev probeEnd (F : LossSAT.Formula I J) :=
  port (color I J 1) (candidate F) (probe I J 1)
noncomputable abbrev dye (F : LossSAT.Formula I J) :=
  shade (color I J 1) (candidate F)

def spoke (F : LossSAT.Formula I J) (x y : Device F) :=
  (x = probeHub F ∧ y = probeEnd F) ∨ (y = probeHub F ∧ x = probeEnd F)

variable {t : Option (Paint I) → Nat}

theorem labels (i : I) (b : Prop) (p : Positive t) (x y : Device F) :
    truss (dye F) (physical F b) t x y ↔ PartBlock.fits t ∧
    PartCone.net (color I J 1) (candidate F) (graph 1 (forbid F) b)
      (member 1 (forbid F) b (base t)) x y := by
  have inc : ∀ a z, graph 1 (forbid F) b a z → candidate F a z := by
    by_cases h : b
    · rw [show b = True from propext (iff_true_intro h)]
      exact fun _ _ u => u
    · rw [show b = False from propext (iff_false_intro h)]
      exact mono _
  have pr : Proper (color I J 1) (candidate F) := by
    rw [eqcol 1 (forbid F) True]
    exact ProfileLogic.proper
  exact PartCone.labels (parts i) (four i) (PartCone.free (parts i) free)
    sym pr inc p x y

theorem trussChange (i : I) (p : Positive t) (x y : Device F) (old : physical F False x y) :
    (truss (dye F) (physical F True) t x y ∧ ¬truss (dye F) (physical F False) t x y) ↔
    spoke F x y ∧ t none ≤ 2 ∧ Hit F (base t) := by
  rw [labels i True p,labels i False p]
  have pt : Positive (base t) := fun c => p _
  have bd (h : Hit F (base t)) (a : t none ≤ 2) : PartBlock.fits t := by
    obtain ⟨f,_,e⟩ := h
    rintro (_|c)
    · exact a
    have v := bounded (fun j => val (f j)) c
    change word f c ≤ cap 1 c at v
    rw [←e] at v
    change base t c ≤ _
    exact Nat.le_trans v (by cases c <;> simp [cap])
  have aux (z : Node I J 1) :
      ((PartBlock.fits t ∧ member 1 (forbid F) True (base t) z) ∧
        ¬(PartBlock.fits t ∧ member 1 (forbid F) False (base t) z)) ↔
      z = probe I J 1 ∧ t none ≤ 2 ∧ Hit F (base t) := by
    constructor
    · rintro ⟨⟨a,b⟩,q⟩
      obtain ⟨r,h⟩ := (coreChange i pt z).mp ⟨b,fun u => q ⟨a,u⟩⟩
      exact ⟨r,a none,h⟩
    · rintro ⟨r,a,h⟩
      obtain ⟨l,k⟩ := (coreChange i pt z).mpr ⟨r,h⟩
      exact ⟨⟨bd h a,l⟩,fun u => k u.2⟩
  rcases x with ((_ | z)|_)|_ <;> rcases y with ((_ | w)|_)|_ <;>
    simp only [spoke,probeHub,probeEnd,hub,port,Sum.inl.injEq,Option.some.injEq,
      reduceCtorEq,and_true,true_and,false_and,and_false,or_false,false_or,iff_false]
  all_goals first
    | exact aux _
    | exact fun ⟨a,k⟩ => k a
    | exact fun ⟨a,k⟩ => k ⟨a.1,old⟩
    | exact old.elim
end ProfileCode
