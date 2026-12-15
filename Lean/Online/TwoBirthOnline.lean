import TwoBirthDelta

namespace TwoBirthHost
open Online SilentCore Cone
variable {d : Nat} {M : Matrix d} {u v : Vec d}
abbrev physical (M : Matrix d) (u v : Vec d) (p : Nat) :=
  host (directed M) (graph (frame M u v p))

theorem within (M : Matrix d) (u v : Vec d) (p : Nat) :
    Hosted (directed M) (graph (frame M u v p)) := by
  intro x y a
  exact (show ButterflyCone.base (directed M) x y from by
    rw [directed,SilentCones.undirected]; exact frameGraph M u v p x y a)

theorem thin {V : Type} {A B : Dig V} (sub : ∀ x y, A x y → B x y)
    (b : Thin B) : Thin A := by
  rintro x ⟨i,j,k,u,v,w,r,s,t⟩
  exact b x ⟨i,j,k,sub _ _ u,sub _ _ v,sub _ _ w,r,s,t⟩

theorem forward (M : Matrix d) (u v : Vec d) (p : Nat) : Thin (frame M u v p) :=
  thin (inside M u v p) (capacity outThin noOut)

theorem backward (M : Matrix d) (u v : Vec d) (p : Nat) : Thin (rev (frame M u v p)) := by
  apply thin (B:=rev (allOn M)) (fun i j => inside M u v p j i)
  have eq : rev (allOn M) = back (rev (Arc M (fun _ => True) (fun _ => True)))
      (sink d) (source d) := by funext i j; simp [rev,allOn,final,back,and_comm]
  rw [eq]
  exact capacity inThin noIn

theorem four (M : Matrix d) (u v : Vec d) (p k : Nat) (x : Node (directed M)) :
    coreAt (physical M u v p) k x ↔ k ≤ 4 :=
  coreFlat (source d) (within _ _ _ _) (forward _ _ _ _) (backward _ _ _ _) k x

theorem actual (M : Matrix d) (u v : Vec d) (p : Nat) :
    let G := physical M u v p
    let F := physical M u v (p+1)
    G = F ∨ ∃ e : Key (directed M), Adds G F (l e) (r e) ∧ outerFace e ≠ innerFace e ∧
      (∀ Q, (Maximal F Q ∧ ¬ Maximal G Q) ↔ Q = outerFace e ∨ Q = innerFace e) ∧
      (∀ Q, Maximal G Q → Maximal F Q) := by
  rcases edits M u v p with eq|⟨e,a,_⟩
  · exact .inl (congrArg (fun D => host (directed M) (graph D)) eq)
  · have o := SilentCones.oriented (allOn M)
    have t := delta (e:=e) o (graphSym _) (TriangleCap.graphFree _) a
    refine .inr ⟨e,edit a,t.1,t.2,noLoss o (graphSym _) (TriangleCap.graphFree _) ?_ a⟩
    intro x
    obtain ⟨y,_,h,_⟩ := SilentCore.base (A:=frame M u v p) x
    exact ⟨y,graphSym _ _ _ h⟩

def stable (M : Matrix d) (u v : Vec d) (p q : Nat) :=
  ∀ x y, physical M u v p x y → physical M u v q x y → ∀ k,
    edgeAt (physical M u v p) k x y ↔ edgeAt (physical M u v q) k x y

theorem frozen (M : Matrix d) (u v : Vec d) (p q : Nat)
    (h : (p ≤ slots d ∧ q ≤ slots d) ∨ ¬yes M u v) : stable M u v p q := by
  intro x y a b k
  have eq : coreAt (graph (frame M u v p)) k = coreAt (graph (frame M u v q)) k :=
    funext fun z => propext ((allFrozen _ _ _ _ _ h).vertices z k)
  rw [physical,physical,labels (within M u v p) (forward _ _ _ _) (backward _ _ _ _),
    labels (within M u v q) (forward _ _ _ _) (backward _ _ _ _),eq]
  apply and_congr_right
  intro _
  rcases x with (_|x)|_ <;> rcases y with (_|y)|_ <;> first
    | exact Iff.rfl
    | exact ⟨fun _ => b,fun _ => a⟩

abbrev probe (M : Matrix d) (u v : Vec d) (p : Nat) :=
  edgeAt (physical M u v p) 3 (hub _) (port _ (sPort d))

theorem answerAt (M : Matrix d) (u v : Vec d) (p : Nat) :
    probe M u v p ↔ coreYes (frame M u v p) := by
  unfold probe physical
  rw [labels (within _ _ _ _) (forward _ _ _ _) (backward _ _ _ _)]
  change (3 ≤ 3 ∧ coreAt _ 3 _) ↔ _
  rw [coreThree]
  exact and_iff_right (Nat.le_refl _)

theorem flag (M : Matrix d) (u v : Vec d) :
    (¬stable M u v (slots d) (slots d+1)) ↔ yes M u v := by
  constructor
  · exact fun h => Classical.byContradiction (fun n => h (frozen _ _ _ _ _ (.inr n)))
  · intro y s
    have p := (answerAt M u v _).mpr ((answers M u v).1.mpr y)
    have t := (s (hub _) (port _ (sPort d)) trivial trivial 3).mpr p
    exact before M u v .core ((answerAt M u v _).mp t)

def result (M : Matrix d) (u v : Vec d) : Interface → Prop
  | .membership => probe M u v (slots d+1)
  | .changed => ¬stable M u v (slots d) (slots d+1)

/-- The same simulator works with a time guarantee restricted to runs
    with zero old truss changes. Every real update has exactly two births. -/
theorem transfer {C : Type} {step : Rollback.Code C} {init : Input d → C}
    {heap : Rollback.Heap} {mode : Interface} {fuel : Nat}
    (runs : ∀ x, ∃ n b, Rollback.Halts step heap (init x) n b ∧
      (b = true ↔ result M x.1 x.2 mode) ∧
      ((∀ p, p ≤ slots d → stable M x.1 x.2 p (p+1)) → n ≤ fuel))
    (xs : List (Input d)) :
    Rollback.stream step fuel heap (xs.map init) = (xs.map (bit M),heap) ∧
    ∀ x, (Rollback.run step fuel heap (init x) []).log.length ≤ fuel := by
  apply Online.transfer (i:=.core) (mode:=mode)
  constructor
  intro x
  obtain ⟨n,b,h,c,t⟩ := runs x
  refine ⟨n,b,h,?_,fun quiet => t fun p _ =>
    frozen _ _ _ _ _ (.inr ((silence _ _ _ _).mp quiet))⟩
  rw [c,decode]
  cases mode
  · exact (answerAt _ _ _ _).trans (answers _ _ _).1
  · exact flag _ _ _

open HostSize
def localPoint {V : Type} {H : Dig V} (e : Key H) : Sum Bool Tag → Node H
  | .inl b => port H (tip e b)
  | .inr t => .inr (e,t)

theorem sparse (M : Matrix d) (u v : Vec d) (p : Nat) :
    Size (Node (directed M)) (465 * square d) ∧
    Edges (physical M u v p) (4448 * square d) := by
  obtain ⟨vs,gs,_⟩ := quadratic M u v p
  have es : Size (Key (directed M)) (88 * square d) :=
    tagged (narrow (candidate M) (fun _ h => h.2))
  have pos : 0 < square d := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have tags : Size Tag 5 := plus (fin 3) bool
  refine ⟨up (plus (opt vs) (prod es tags)) (by omega),?_⟩
  have base : Edges (TriangleCap.star (graph (frame M u v p)) (fun _ => True))
      (88*square d + (24*square d)*2) := by
    apply appendImage gs (fun z => (some z.1,some z.2)) (prod vs bool)
      (fun z => if z.2 then (none,some z.1) else (some z.1,none))
    rintro ⟨_|x,_|y⟩ m
    · exact False.elim m
    · exact .inr ⟨(y,true),trivial,rfl⟩
    · exact .inr ⟨(x,false),trivial,rfl⟩
    · exact .inl ⟨(x,y),m,rfl⟩
  apply up (n:=88*square d + (24*square d)*2 + (88*square d)*(7*7)) _ (by omega)
  apply appendImage base (fun z => (.inl z.1,.inl z.2))
    (prod es (prod (plus bool tags) (plus bool tags)))
    (fun z => (localPoint z.1 z.2.1,localPoint z.1 z.2.2))
  have tipOf : ∀ (e : Key (directed M)) x t, attached e x t → ∃ b, x = tip e b := by
    rintro e x (i|b) h
    · rcases (show x = e.val.1 ∨ x = e.val.2 from h) with t|t
      · exact ⟨false,t⟩
      · exact ⟨true,t⟩
    · exact ⟨b,h⟩
  rintro ⟨a|⟨e,i⟩,b|⟨f,j⟩⟩ m
  · left
    exact ⟨(a,b),by cases a <;> cases b <;> exact m,rfl⟩
  · cases a with
    | none => exact False.elim m
    | some x =>
      obtain ⟨c,rfl⟩ := tipOf f x j m
      exact .inr ⟨(f,.inl c,.inr j),trivial,rfl⟩
  · cases b with
    | none => exact False.elim m
    | some x =>
      obtain ⟨c,rfl⟩ := tipOf e x i m
      exact .inr ⟨(e,.inr i,.inl c),trivial,rfl⟩
  · have eq : e = f := m.1
    subst f
    exact .inr ⟨(e,.inr i,.inr j),trivial,rfl⟩

end TwoBirthHost
