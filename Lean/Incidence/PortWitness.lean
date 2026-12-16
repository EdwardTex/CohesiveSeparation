import PortDepth

namespace PortWitness
open PortMessages PortDepth Cone
variable {V I : Type} [DecidableEq I] (G : Host V I)

abbrev Parent (V I : Type) := Option (V × I)
abbrev Assignment (V I : Type) := List (I × Nat) → V

def quota (p : Parent V I) (u : V) (j : I) :=
  match p with
  | none => G.need u j
  | some (_,i) => residual (G.need u j) (G.rev i) j

def permit (p : Parent V I) (j : I) (w : V) :=
  match p with
  | none => True
  | some (v,i) => j = G.rev i → w ≠ v

def check (n : Nat) (p : Parent V I) (u : V) :=
  ∀ j, Many (quota G p u j)
    (fun w => child G (rounds G n) u j w ∧ permit G p j w)

-- A single naming of positions. Checking a parent-child pair, a
-- grandparent-child pair and pairs of siblings suffices.
def fits : Nat → Parent V I → Assignment V I → Prop
  | 0,_,_ => True
  | n+1,p,f => ∀ j,
      (∀ t : Fin (quota G p (f []) j),
        G.edge (f []) j (f [(j,t.val)]) ∧ permit G p j (f [(j,t.val)]) ∧
        fits n (some (f [],j)) (fun s => f ((j,t.val)::s))) ∧
      ∀ a b : Fin (quota G p (f []) j), f [(j,a.val)] = f [(j,b.val)] → a = b

theorem next (n : Nat) (u : V) (j : I) (w : V) :
    rounds G (n+1) u j w ↔ check G n (some (u,j)) w := Iff.rfl

theorem extract (n : Nat) (p : Parent V I) (f : Assignment V I)
    (h : fits G (n+1) p f) : check G n p (f []) := by
  induction n generalizing p f with
  | zero =>
    intro j
    refine ⟨fun t => f [(j,t.val)],?_,(h j).2⟩
    intro t
    have e := (h j).1 t
    exact ⟨⟨e.1,trivial⟩,e.2.1⟩
  | succ n ih =>
    intro j
    refine ⟨fun t => f [(j,t.val)],?_,(h j).2⟩
    intro t
    have e := (h j).1 t
    exact ⟨⟨e.1,ih _ _ e.2.2⟩,e.2.1⟩

theorem build (n : Nat) (p : Parent V I) (u : V) (h : check G n p u) :
    ∃ f : Assignment V I, f [] = u ∧ fits G (n+1) p f := by
  induction n generalizing p u with
  | zero =>
    let g := fun j => Classical.choose (h j)
    let f : Assignment V I := fun s => match s with
      | [] => u
      | (j,t)::_ => if d : t < quota G p u j then g j ⟨t,d⟩ else u
    refine ⟨f,rfl,?_⟩
    intro j
    have e := Classical.choose_spec (h j)
    constructor
    · intro t
      have eq : f [(j,t.val)] = g j t := dif_pos t.isLt
      rw [eq]
      exact ⟨(e.1 t).1.1,(e.1 t).2,trivial⟩
    · intro a b eq
      apply e.2 a b
      simpa [f,a.isLt,b.isLt,g] using eq
  | succ n ih =>
    let g := fun j => Classical.choose (h j)
    have sub (j : I) (t : Fin (quota G p u j)) :=
      ih (some (u,j)) (g j t) ((Classical.choose_spec (h j)).1 t).1.2
    let f : Assignment V I := fun s => match s with
      | [] => u
      | (j,t)::l => if d : t < quota G p u j then
          Classical.choose (sub j ⟨t,d⟩) l else u
    have eq (j : I) (t : Fin (quota G p u j)) :
        (fun s => f ((j,t.val)::s)) = Classical.choose (sub j t) :=
      funext (fun _ => dif_pos t.isLt)
    have val (j : I) (t : Fin (quota G p u j)) : f [(j,t.val)] = g j t :=
      (congrFun (eq j t) []).trans (Classical.choose_spec (sub j t)).1
    refine ⟨f,rfl,?_⟩
    intro j
    have e := Classical.choose_spec (h j)
    constructor
    · intro t
      rw [val j t,eq j t]
      exact ⟨(e.1 t).1.1,(e.1 t).2,(Classical.choose_spec (sub j t)).2⟩
    · intro a b m
      rw [val j a,val j b] at m
      exact e.2 a b m

theorem positions {r : I → Nat} (ok : rankOK G r) {n} (limit : ∀ i, r i < n) (u : V) :
    DemandCycle.live G.toSystem u ↔
    ∃ f : Assignment V I, f [] = u ∧ fits G (n+1) none f := by
  rw [bounded G ok limit]
  constructor
  · intro h
    exact build G n none u (fun j => BlockTools.mono (fun _ q => ⟨q,trivial⟩) (h j))
  · rintro ⟨f,rfl,p⟩ j
    exact BlockTools.mono (fun _ q => q.1) (extract G n none f p j)

end PortWitness
