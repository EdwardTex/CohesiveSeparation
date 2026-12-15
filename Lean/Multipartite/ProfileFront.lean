import ProfileSAT

/- Maximal thresholds form the boundary of a down-set. For the SAT
   encoding, the old maxima lost are edges of the satisfying subcube graph. -/
namespace ProfileFront
open ProfileCode ProfileLogic Part
open ProfileLogic.Color
open scoped Classical
variable {I J : Type} {F : LossSAT.Formula I J} {f g : I → Bool}
    {t u : Level I} {i j : I}

def le (t u : Level I) := ∀ c, t c ≤ u c
def live (F : LossSAT.Formula I J) (on : Prop) (t : Level I) :=
  Positive t ∧ member 1 (forbid F) on t (probe I J 1)
def top (F : LossSAT.Formula I J) (on : Prop) (t : Level I) :=
  live F on t ∧ ∀ u, live F on u → le t u → u = t
noncomputable def turn (f : I → Bool) (i : I) := fun j => if j = i then !(f j) else f j
noncomputable def face (f : I → Bool) (i : I) : Level I
  | data j b => if j = i then 1 else word f (data j b)
  | pin _ => 1

theorem code (f : I → Bool) (i : I) (b : Bool) :
    word f (data i b) = if f i = b then 1 else 2 := by
  cases h : f i <;> cases b <;> simp [word,encode,pair,val,h]

theorem positiveWord (f : I → Bool) : Positive (word f) := positive _

theorem post (i : I) (F : LossSAT.Formula I J) (t : Level I) :
    live F True t ↔ Positive t ∧ ∃ f, le t (word f) := by
  constructor
  · rintro ⟨pt,m⟩
    obtain ⟨b,p⟩ := (readout i pt _).mp m
    have q : covered 1 t := p.1
    let f := fun j => bit (Classical.choose (q j))
    refine ⟨pt,f,?_⟩
    rintro (⟨j,d⟩|k)
    · simp only [word,encode,f,bijective]
      exact Classical.choose_spec (q j) d
    · exact b _
  · rintro ⟨pt,f,l⟩
    refine ⟨pt,(readout i pt _).mpr ⟨?_,?_⟩⟩
    · exact fun c => Nat.le_trans (l c) (ProfileCode.bounded (fun i => val (f i)) c)
    · exact ⟨fun j => ⟨val (f j),fun b => l _⟩,.inr trivial⟩

theorem maximalWord (i : I) (F : LossSAT.Formula I J) (f : I → Bool) :
    top F True (word f) := by
  refine ⟨(post i _ _).mpr ⟨positiveWord _,f,fun _ => Nat.le_refl _⟩,?_⟩
  intro u a h
  obtain ⟨_,g,l⟩ := (post i F u).mp a
  have e : (fun j => val (f j)) = fun j => val (g j) :=
    anti (n:=1) (fun c => Nat.le_trans (h c) (l c))
  have eq : word f = word g := congrArg encode e
  rw [←eq] at l
  exact funext fun c => Nat.le_antisymm (l c) (h c)

theorem birth (i : I) :
    (top F True t ∧ ¬top F False t) ↔ Hit F t := by
  constructor
  · rintro ⟨m,n⟩
    refine ((coreChange i m.1.1 _).mp ⟨m.1.2,?_⟩).2
    intro a
    apply n
    refine ⟨⟨m.1.1,a⟩,fun u b h => m.2 _ ?_ h⟩
    obtain ⟨s,g⟩ := (readout i b.1 _).mp b.2
    exact ⟨b.1,(readout i b.1 _).mpr ⟨s,g.1,.inr trivial⟩⟩
  · rintro ⟨f,p,rfl⟩
    exact ⟨maximalWord i F f,fun h =>
      ((coreChange (F:=F) i (positiveWord f) _).mpr ⟨rfl,f,p,rfl⟩).2 h.1.2⟩

theorem under (f : I → Bool) (i : I) : le (face f i) (word f) := by
  rintro (⟨j,b⟩|k)
  · simp [face,code]; split <;> split <;> decide
  · exact Nat.le_refl _

theorem flipFace (f : I → Bool) (i : I) : face (turn f i) i = face f i := by
  funext c; rcases c with ⟨j,b⟩|k
  · by_cases h : j = i <;> simp [face,code,turn,h]
  · rfl

theorem strict (f : I → Bool) (i : I) : face f i ≠ word f := by
  intro e
  have a := congrFun e (data i (!(f i)))
  simp [face,code] at a

theorem inside (h : le (face f i) (word g)) : g = f ∨ g = turn f i := by
  have a : ∀ j, j ≠ i → g j = f j := by
    intro j n
    have q := h (data j (g j))
    by_cases e : f j = g j
    · exact e.symm
    simp [face,n,code,e] at q
  by_cases e : g i = f i
  · exact .inl (funext fun j => by by_cases n : j = i; exact n.symm ▸ e; exact a _ n)
  right
  funext j
  by_cases n : j = i
  · subst j; simp [turn,ProfileLogic.flip (Ne.symm e)]
  · simp [turn,n,a _ n]

theorem oneStep (l : le (face f i) u) (r : le u (word f)) (n : u ≠ face f i) :
    u = word f := by
  have tight (c : Paint I) (e : face f i c = word f c) : u c = word f c :=
    Nat.le_antisymm (r c) (e ▸ l c)
  by_cases e : u (data i (!(f i))) = word f (data i (!(f i)))
  · funext c
    rcases c with ⟨j,b⟩|k
    · by_cases q : j = i
      · subst j
        by_cases p : f i = b
        · exact tight _ (by simp [face,code,p])
        rw [ProfileLogic.flip p]; exact e
      · exact tight _ (by simp [face,q])
    · exact tight _ rfl
  apply False.elim; apply n
  funext c
  rcases c with ⟨j,b⟩|k
  · by_cases q : j = i
    · subst j
      have a := r (data i b)
      have d := l (data i b)
      by_cases p : f i = b
      · simp [face,code,p] at a d ⊢; omega
      rw [ProfileLogic.flip p] at a d ⊢
      simp [face,code] at e a d ⊢; omega
    · simp [face,q]; exact tight _ (by simp [face,q])
  · exact tight _ rfl

theorem subface (l : le t (word f)) (p : Positive t) (n : t ≠ word f) :
    ∃ i, le t (face f i) := by
  have w : ∃ c, t c ≠ word f c := by
    apply Classical.byContradiction
    intro h
    exact n (funext fun c => Classical.byContradiction fun e => h ⟨c,e⟩)
  obtain ⟨(⟨i,b⟩|k),a⟩ := w
  · refine ⟨i,?_⟩
    rintro (⟨j,d⟩|k)
    · by_cases e : j = i
      · subst j
        have h := l (data i b)
        have q := l (data i d)
        have m := p (data i b)
        cases s : f i <;> cases b <;> cases d <;>
          simp [face,code,s] at a h q ⊢ <;> omega
      · simp [face,e]; exact l _
    · exact l _
  · have h : t (pin k) ≤ 1 := l _
    have q := p (pin k)
    exact (a (Nat.le_antisymm h q)).elim

theorem faceOld (p : LossSAT.Sat F f) (i : I) : live F False (face f i) := by
  have pt : Positive (face f i) := by
    rintro (⟨j,b⟩|k)
    · simp [face,code]; split <;> first | decide | split <;> decide
    · exact Nat.zero_lt_succ _
  exact ⟨pt,strictFace i ((sat f).mpr p) pt (under f i) (strict f i)⟩

theorem loss (a : I) :
    (top F False t ∧ ¬top F True t) ↔
      ∃ f i, LossSAT.Sat F f ∧ LossSAT.Sat F (turn f i) ∧ t = face f i := by
  constructor
  · rintro ⟨m,n⟩
    have u : live F True t := by
      obtain ⟨s,g⟩ := (readout a m.1.1 _).mp m.1.2
      exact ⟨m.1.1,(readout a m.1.1 _).mpr ⟨s,g.1,.inr trivial⟩⟩
    have upgrade : ∀ g, le t (word g) → t ≠ word g → LossSAT.Sat F g := by
      intro g l q
      have p := maximalWord a F g
      obtain ⟨f,v,e⟩ := (birth a).mp ⟨p,fun old => q (m.2 _ old.1 l).symm⟩
      exact (unique e).symm ▸ v
    obtain ⟨_,f,l⟩ := (post a F t).mp u
    have q : t ≠ word f := by rintro rfl; exact n (maximalWord a F f)
    have p := upgrade f l q
    obtain ⟨i,h⟩ := subface l u.1 q
    have eq := m.2 _ (faceOld p i) h
    refine ⟨f,i,p,upgrade _ ?_ ?_,eq.symm⟩
    · rw [←eq,←flipFace f i]
      exact under _ _
    · rw [←eq,←flipFace f i]
      exact strict _ _
  · rintro ⟨f,i,p,q,rfl⟩
    refine ⟨⟨faceOld p i,?_⟩,fun m => strict f i
      (m.2 _ (maximalWord i F f).1 (under f i)).symm⟩
    intro u m h
    apply Classical.byContradiction
    intro n
    have v : live F True u := by
      obtain ⟨s,g⟩ := (readout i m.1 _).mp m.2
      exact ⟨m.1,(readout i m.1 _).mpr ⟨s,g.1,.inr trivial⟩⟩
    obtain ⟨_,g,l⟩ := (post i F u).mp v
    have r := inside (f:=f) (i:=i) (g:=g) (fun c => Nat.le_trans (h c) (l c))
    have a : face g i = face f i := by
      rcases r with rfl|rfl
      · rfl
      · exact flipFace _ _
    have b : LossSAT.Sat F g := r.elim (fun e => e.symm ▸ p) (fun e => e.symm ▸ q)
    rw [←a] at h n
    have eq := oneStep h l n
    exact ((coreChange (F:=F) i v.1 _).mpr ⟨rfl,g,b,eq⟩).2 m.2

theorem sameFace (h : face f i = face g j) : i = j ∧ (g = f ∨ g = turn f i) := by
  refine ⟨?_,inside ?_⟩
  · by_cases e : i = j
    · exact e
    have a := congrFun h (data i (!(g i)))
    simp [face,code,e] at a
  · rw [h]; exact under _ _
end ProfileFront
