import SilentCore

/- A square Boolean bilinear query. Four families of directed chains
   replace the binary trees, so the indices also give a topological rank. -/
namespace Online
open SilentCore hiding row
abbrev Idx (d : Nat) := Fin (d+1)
abbrev Vec (d : Nat) := Idx d → Prop
abbrev Matrix (d : Nat) := Dig (Idx d)

inductive Site (d : Nat)
  | input (i : Idx d)
  | row (i j : Idx d)
  | col (j i : Idx d)
  | output (j : Idx d)
  deriving DecidableEq

open Site
variable {d : Nat} {M : Matrix d} {u v : Vec d}

def yes (M : Matrix d) (u v : Vec d) := ∃ i j, u i ∧ M i j ∧ v j
abbrev source (d : Nat) := @input d 0
abbrev sink (d : Nat) := @output d (Fin.last d)

inductive Arc (M : Matrix d) (u v : Vec d) : Site d → Site d → Prop
  | nextIn (i j : Idx d) : i.val + 1 = j.val → Arc M u v (.input i) (.input j)
  | enter (i : Idx d) : u i → Arc M u v (.input i) (.row i 0)
  | nextRow (i j l : Idx d) : j.val + 1 = l.val → Arc M u v (.row i j) (.row i l)
  | cross (i j : Idx d) : M i j → Arc M u v (.row i j) (.col j i)
  | nextCol (j i l : Idx d) : i.val + 1 = l.val → Arc M u v (.col j i) (.col j l)
  | leave (j : Idx d) : v j → Arc M u v (.col j (Fin.last d)) (.output j)
  | nextOut (i j : Idx d) : i.val + 1 = j.val → Arc M u v (.output i) (.output j)

def rank : Site d → Nat
  | input i => i.val
  | row _ j => d+1 + j.val
  | col _ i => 2*(d+1) + i.val
  | output j => 3*(d+1) + j.val

theorem order : Ordered (Arc M u v) rank := by
  rintro _ _ a
  cases a <;> simp only [rank] <;> omega

theorem bounded (x : Site d) : rank x < 4*(d+1) := by
  cases x <;> simp only [rank] <;> omega

theorem noIn (x : Site d) : ¬ Arc M u v x (source d) := by
  intro a
  have h := order _ _ a
  simp [rank,source] at h

theorem noOut (x : Site d) : ¬ Arc M u v (sink d) x := by
  intro a
  have h := order _ _ a
  have b := bounded x
  change 3*(d+1)+d < rank x at h
  omega

theorem outThin : Thin (Arc M u v) := by
  rintro x ⟨a,b,c,p,q,r,ab,ac,bc⟩
  cases p <;> cases q <;> cases r <;> simp_all [Fin.ext_iff] <;> omega

theorem inThin : Thin (rev (Arc M u v)) := by
  rintro x ⟨a,b,c,p,q,r,ab,ac,bc⟩
  unfold rev at p q r
  cases p <;> cases q <;> cases r <;> simp_all [Fin.ext_iff] <;> omega

def reached (M : Matrix d) (u v : Vec d) : Site d → Prop
  | input _ => True
  | row i _ => u i
  | col j _ => ∃ i, u i ∧ M i j
  | output _ => yes M u v

theorem invariant {x : Site d} (p : Path (Arc M u v) (source d) x) : reached M u v x := by
  induction p with
  | refl => trivial
  | step p a ih =>
    cases a with
    | enter _ h => exact h
    | cross i _ h => exact ⟨i,ih,h⟩
    | leave j h =>
      obtain ⟨i,m,g⟩ := ih
      exact ⟨i,j,m,g,h⟩
    | _ => exact ih

theorem along {V : Type} {A : Dig V} {s : V} (f : Idx d → V)
    (a : ∀ i j : Idx d, i.val + 1 = j.val → A (f i) (f j))
    (i j : Idx d) (le : i.val ≤ j.val) (p : Path A s (f i)) : Path A s (f j) := by
  induction j using (measure Fin.val).wf.induction with
  | h j ih =>
    by_cases e : i = j
    · exact e ▸ p
    have ne : i.val ≠ j.val := fun t => e (Fin.ext t)
    let l : Idx d := ⟨j.val-1,by omega⟩
    exact .step (ih l (by change l.val < j.val; dsimp [l]; omega)
      (by dsimp [l]; omega)) (a l j (by dsimp [l]; omega))

theorem query : Path (Arc M u v) (source d) (sink d) ↔ yes M u v := by
  constructor
  · exact fun h => invariant h
  · rintro ⟨i,j,p,m,q⟩
    have a : Path (Arc M u v) (source d) (input i) :=
      along input Arc.nextIn 0 i (Nat.zero_le _) .refl
    have b := along (row i) (Arc.nextRow i) 0 j (Nat.zero_le _) (a.step (.enter i p))
    have c := along (col j) (Arc.nextCol j) i (Fin.last d) (by simp; omega)
      (b.step (.cross i j m))
    exact along output Arc.nextOut j (Fin.last d) (by simp; omega) (c.step (.leave j q))

/- Slot p processes one possible switch (idle for a zero bit).
   The final slot inserts the back arc. -/
abbrev slots (d : Nat) := 2*(d+1)
def first (u : Vec d) (p : Nat) : Vec d := fun i => u i ∧ i.val < p
def second (v : Vec d) (p : Nat) : Vec d := fun j => v j ∧ d+1+j.val < p
def stage (M : Matrix d) (u v : Vec d) (p : Nat) : Dig (Site d) :=
  Arc M (first u p) (second v p)
def final (M : Matrix d) (u v : Vec d) :=
  back (Arc M u v) (source d) (sink d)
def frame (M : Matrix d) (u v : Vec d) (p : Nat) : Dig (Site d) :=
  if p ≤ slots d then stage M u v p else final M u v
def allOn (M : Matrix d) := final M (fun _ => True) (fun _ => True)

theorem arcMono {u' v' : Vec d} (l : ∀ i, u i → u' i) (r : ∀ j, v j → v' j) :
    ∀ x y, Arc M u v x y → Arc M u' v' x y := by
  rintro _ _ a
  cases a with
  | enter i h => exact .enter _ (l i h)
  | leave j h => exact .leave _ (r j h)
  | _ => constructor <;> assumption

theorem inside (M : Matrix d) (u v : Vec d) (p : Nat) :
    ∀ x y, frame M u v p x y → allOn M x y := by
  intro x y
  unfold frame
  split
  · exact fun a => .inl (arcMono (fun _ _ => trivial) (fun _ _ => trivial) x y a)
  · exact fun a => Or.imp_left (arcMono (fun _ _ => trivial) (fun _ _ => trivial) x y) a

theorem start (M : Matrix d) (u v : Vec d) :
    frame M u v 0 = Arc M (fun _ => False) (fun _ => False) := by
  have a : first u 0 = fun _ => False := by funext x; simp [first]
  have b : second v 0 = fun _ => False := by funext x; simp [second]
  simp [frame,stage,a,b]

theorem lastStage (M : Matrix d) (u v : Vec d) :
    stage M u v (slots d) = Arc M u v := by
  have l : first u (slots d) = u := by
    funext i
    exact propext ⟨And.left,fun h => ⟨h,by unfold slots; omega⟩⟩
  have r : second v (slots d) = v := by
    funext i
    exact propext ⟨And.left,fun h => ⟨h,by unfold slots; omega⟩⟩
  rw [stage,l,r]

def Switch (u v : Vec d) (p : Nat) (x y : Site d) :=
  (∃ i, u i ∧ i.val = p ∧ x = input i ∧ y = row i 0) ∨
  (∃ j, v j ∧ d+1+j.val = p ∧ x = col j (Fin.last d) ∧ y = output j)

theorem switches (M : Matrix d) (u v : Vec d) (p : Nat) (x y : Site d) :
    stage M u v (p+1) x y ↔ stage M u v p x y ∨ Switch u v p x y := by
  constructor
  · intro a
    cases a with
    | enter i h =>
      obtain ⟨a,b⟩ := h
      by_cases t : i.val = p
      · exact .inr (.inl ⟨i,a,t,rfl,rfl⟩)
      exact .inl (.enter _ ⟨a,by omega⟩)
    | leave j h =>
      obtain ⟨a,b⟩ := h
      by_cases t : d+1+j.val = p
      · exact .inr (.inr ⟨j,a,t,rfl,rfl⟩)
      exact .inl (.leave _ ⟨a,by omega⟩)
    | _ => left; constructor <;> assumption
  · rintro (a|⟨i,m,t,rfl,rfl⟩|⟨j,m,t,rfl,rfl⟩)
    · exact arcMono (u:=first u p) (v:=second v p)
        (fun _ h => ⟨h.1,Nat.lt_succ_of_lt h.2⟩)
        (fun _ h => ⟨h.1,Nat.lt_succ_of_lt h.2⟩) _ _ a
    · exact .enter _ ⟨m,by omega⟩
    · exact .leave _ ⟨m,by omega⟩

theorem uniqueSwitch {p : Nat} {x y a b : Site d} (m : Switch u v p x y)
    (n : Switch u v p a b) : x = a ∧ y = b := by
  rcases m with ⟨i,_,e,rfl,rfl⟩|⟨i,_,e,rfl,rfl⟩ <;>
    rcases n with ⟨j,_,f,rfl,rfl⟩|⟨j,_,f,rfl,rfl⟩
  all_goals first | omega | have : i = j := Fin.ext (by omega); subst j; exact ⟨rfl,rfl⟩

def One {V : Type} (A B : Dig V) :=
  A = B ∨ ∃ s t, ¬A t s ∧ B = back A s t

theorem singleStep (M : Matrix d) (u v : Vec d) (p : Nat) :
    One (frame M u v p) (frame M u v (p+1)) := by
  rcases Nat.lt_trichotomy p (slots d) with lt|rfl|gt
  · rw [frame,if_pos (by omega),frame,if_pos (by omega)]
    by_cases ex : ∃ a b, Switch u v p a b ∧ ¬stage M u v p a b
    · obtain ⟨a,b,s,n⟩ := ex
      right
      refine ⟨b,a,n,?_⟩
      funext x y
      rw [eq_iff_iff,switches,back]
      exact or_congr Iff.rfl ⟨fun m => uniqueSwitch m s,by rintro ⟨rfl,rfl⟩; exact s⟩
    · left
      funext x y
      rw [eq_iff_iff,switches]
      exact ⟨Or.inl,fun h => h.elim id (fun m => Classical.byContradiction
        (fun n => ex ⟨x,y,m,n⟩))⟩
  · simp only [frame,if_pos (Nat.le_refl _),if_neg (Nat.not_succ_le_self _),lastStage]
    exact .inr ⟨_,_,noOut _,rfl⟩
  · left
    rw [frame,if_neg (by omega),frame,if_neg (by omega)]

theorem prefixTwo (M : Matrix d) (u v : Vec d) (p : Nat)
    (h : p ≤ slots d ∨ ¬yes M u v) : ∀ x, Two (graph (frame M u v p)) x := by
  unfold frame
  split
  · exact (SilentCore.query (A:=stage M u v p) order bounded outThin inThin noOut noIn).1
  · rename_i late
    exact (SilentCore.query (A:=Arc M u v) order bounded outThin inThin noOut noIn).2.2
      (fun a => h.resolve_left late (query.mp a))

end Online
