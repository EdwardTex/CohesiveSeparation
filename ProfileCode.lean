import ProfileLogic

/- Two positive coordinates encode each value. Guard vertices detect
   every tuple below the constant-sum diagonal and any forbidden box. -/
namespace ProfileCode
open ProfileLogic Part SilentCore
open ProfileLogic.Color
open scoped Classical
variable {I J : Type} {n : Nat}

abbrev Value (n : Nat) := Fin (n+1)
abbrev Box (I : Type) := I → Bool → Nat
abbrev Scheme (I J : Type) := J → Box I
abbrev Paint (I : Type) := Color I (Option I)
abbrev Level (I : Type) := Paint I → Nat

def pair (n : Nat) (a : Value n) (b : Bool) := if b then n+1-a.val else a.val+1
def encode (f : I → Value n) : Level I
  | data i b => pair n (f i) b
  | pin _ => 1

def below (t : Level I) (r : Box I) := ∀ i b, t (data i b) ≤ r i b
def legal (F : Scheme I J) (f : I → Value n) :=
  ∀ j, ¬below (encode f) (F j)

def covered (n : Nat) (t : Level I) :=
  ∀ i, ∃ a : Value n, ∀ b, t (data i b) ≤ pair n a b

def slack (n : Nat) (t : Level I) :=
  ∃ i, ∃ a : Fin n, t (data i false) ≤ a.val+1 ∧ t (data i true) ≤ n-a.val

def blocked (n : Nat) (F : Scheme I J) (t : Level I) :=
  slack n t ∨ ∃ j, below t (F j)

theorem positive (f : I → Value n) : Positive (encode f) := by
  rintro (⟨i,b⟩|k)
  · cases b <;> simp [encode,pair] <;> omega
  · exact Nat.zero_lt_succ _

theorem bounded (f : I → Value n) : fits n (encode f) := by
  rintro (⟨i,b⟩|k)
  · cases b <;> simp [encode,pair,cap] <;> omega
  · exact Nat.le_refl _

theorem anti {f g : I → Value n} (h : ∀ c, encode f c ≤ encode g c) : f = g := by
  funext i
  have a := h (data i true)
  have b := h (data i false)
  simp [encode,pair] at a b
  exact Fin.ext (by omega)

theorem coverIff (t : Level I) (pt : Positive t) (lt : fits n t) :
    covered n t ↔ ∀ i, t (data i false) + t (data i true) ≤ n+2 := by
  constructor
  · intro h i
    obtain ⟨a,p⟩ := h i
    have l := p false
    have r := p true
    simp [pair] at l r
    omega
  · intro h i
    have p := pt (data i false)
    have l := lt (data i false)
    have s := h i
    simp [cap] at l
    refine ⟨⟨t (data i false)-1,by omega⟩,?_⟩
    intro b; cases b <;> simp [pair] <;> omega

theorem slackIff (t : Level I) (pt : Positive t) :
    slack n t ↔ ∃ i, t (data i false) + t (data i true) < n+2 := by
  constructor
  · rintro ⟨i,a,l,r⟩
    exact ⟨i,by omega⟩
  · rintro ⟨i,h⟩
    have a := pt (data i false)
    have b := pt (data i true)
    exact ⟨i,⟨t (data i false)-1,by omega⟩,by simp; omega,by simp; omega⟩

theorem decode {F : Scheme I J} {t : Level I} (pt : Positive t) (lt : fits n t) :
    covered n t ∧ ¬blocked n F t ↔ ∃ f : I → Value n, legal F f ∧ t = encode f := by
  constructor
  · rintro ⟨a,q⟩
    have s := (coverIff _ pt lt).mp a
    have z : ¬slack n t := fun u => q (.inl u)
    let f : I → Value n := fun i =>
      ⟨t (data i false)-1,by have h := lt (data i false); simp [cap] at h; omega⟩
    have eq : t = encode f := by
      funext c
      have u := lt c
      have p := pt c
      rcases c with ⟨i,b⟩|k
      · have v := s i
        have l : ¬t (data i false) + t (data i true) < n+2 :=
          fun h => z ((slackIff _ pt).mpr ⟨i,h⟩)
        have h := pt (data i false)
        cases b <;> simp [f,encode,pair] <;> omega
      · simp [encode,cap] at u ⊢
        omega
    exact ⟨f,fun j b => q (.inr ⟨j,eq.symm ▸ b⟩),eq⟩
  · rintro ⟨f,u,rfl⟩
    refine ⟨fun i => ⟨f i,fun _ => Nat.le_refl _⟩,?_⟩
    rintro (s|⟨j,b⟩)
    · obtain ⟨i,m⟩ := (slackIff _ pt).mp s
      simp [encode,pair] at m
      omega
    · exact u j b

inductive Gate (I J : Type) (n : Nat)
  | root
  | choice (i : I) (a : Value n)
  | less (i : I) (a : Fin n)
  | veto (j : J)
  | switch
open Gate
abbrev Node (I J : Type) (n : Nat) := Point I (Option I) (Gate I J n) n

def tag : Gate I J n → Bool × Option I
  | root => (false, none)
  | choice i _ => (true, some i)
  | _ => (true, none)

noncomputable def limit (F : Scheme I J) : Gate I J n → Box I
  | choice i a => fun j b => if j = i then pair n a b else n+1
  | less i a => fun j b => if j = i then (if b then n-a.val else a.val+1) else n+1
  | veto j => F j
  | _ => fun _ _ => n+1

def connect (on : Prop) (g h : Gate I J n) :=
  g = root ∧ h ≠ root ∧ (h = switch → on)

noncomputable def net (n : Nat) (F : Scheme I J) (on : Prop) :
    Net I (Option I) (Gate I J n) where
  label := tag
  limit := limit F
  need := fun g k => g = root ∧ k.1 = true
  feed := connect on
  rank := fun g => if g = root then 1 else 0
  other := by rintro g k ⟨rfl,p⟩; simp [tag,p]
  direction := by
    rintro g h ⟨rfl,ne,_⟩; cases h <;> simp [tag] at ne ⊢
  order := by rintro g h ⟨rfl,ne,_⟩; simp [ne]

def run (n : Nat) (F : Scheme I J) (on : Prop) (t : Level I) : Gate I J n → Prop
  | root => covered n t ∧ (blocked n F t ∨ on)
  | choice i a => ∀ b, t (data i b) ≤ pair n a b
  | less i a => t (data i false) ≤ a.val+1 ∧ t (data i true) ≤ n-a.val
  | veto j => below t (F j)
  | switch => True

variable {F : Scheme I J} {on : Prop} {t : Level I}

theorem eval (F : Scheme I J) (on : Prop) (lt : fits n t) :
    Eval (net n F on) t (run n F on t) := by
  have u : ∀ i b, t (data i b) ≤ n+1 := fun i b => lt _
  intro g
  cases g with
  | root =>
    constructor
    · rintro ⟨h,r⟩
      refine ⟨u,?_⟩
      rintro ⟨s,k⟩ ⟨_,p⟩
      change s = true at p
      subst s
      cases k with
      | some i =>
        obtain ⟨x,w⟩ := h i
        exact ⟨choice i x,⟨rfl,by simp,by simp⟩,rfl,w⟩
      | none =>
        rcases r with (⟨i,a,l,r⟩|⟨j,b⟩)|q
        · exact ⟨less i a,⟨rfl,by simp,by simp⟩,rfl,l,r⟩
        · exact ⟨veto j,⟨rfl,by simp,by simp⟩,rfl,b⟩
        · exact ⟨switch,⟨rfl,by simp,fun _ => q⟩,rfl,trivial⟩
    · rintro ⟨_,h⟩
      constructor
      · intro i
        obtain ⟨z,_,d,p⟩ := h (true,some i) ⟨rfl,rfl⟩
        change tag z = _ at d
        cases z <;> simp [tag] at d
        subst i
        exact ⟨_,p⟩
      · obtain ⟨z,e,d,p⟩ := h (true,none) ⟨rfl,rfl⟩
        change tag z = _ at d
        cases z <;> simp [tag] at d
        · exact .inl (.inl ⟨_,_,p⟩)
        · exact .inl (.inr ⟨_,p⟩)
        · exact .inr (e.2.2 rfl)
  | choice i a =>
    simp only [run,net,limit]
    constructor
    · intro h
      refine ⟨fun j b => ?_,by simp⟩
      split
      · subst j; exact h _
      · exact u _ _
    · intro h b; simpa using h.1 i b
  | less i a =>
    simp only [run,net,limit]
    constructor
    · intro h
      refine ⟨fun j b => ?_,by simp⟩
      split
      · subst j; cases b
        · exact h.1
        · exact h.2
      · exact u _ _
    · intro h; exact ⟨by simpa using h.1 i false,by simpa using h.1 i true⟩
  | veto j => simp [run,net,limit,below]
  | switch => simp [run,net,limit,u]

theorem parts (i : I) : ThreeParts (Paint I) := by
  intro a b
  let x : Paint I := pin (false,none)
  let y : Paint I := pin (true,none)
  let z : Paint I := data i true
  have p : x ≠ y := by simp [x,y]
  have q : x ≠ z := by simp [x,z]
  have r : y ≠ z := by simp [y,z]
  by_cases h : a ≠ x ∧ b ≠ x
  · exact ⟨x,h⟩
  by_cases l : a ≠ y ∧ b ≠ y
  · exact ⟨y,l⟩
  exact ⟨z,by grind⟩

theorem four (i : I) : PartBlock.FourParts (Option (Paint I)) := by
  intro a b c
  by_cases q : a ≠ none ∧ b ≠ none ∧ c ≠ none
  · exact ⟨none,q⟩
  let f := fun p : Option (Paint I) => p.getD (data i true)
  have diff : ∀ p k, f p ≠ k → p ≠ some k := by rintro _ _ h rfl; exact h rfl
  rcases a with _|a
  · obtain ⟨k,l,r⟩ := parts i (f b) (f c)
    exact ⟨some k,by simp,diff _ _ l,diff _ _ r⟩
  rcases b with _|b
  · obtain ⟨k,l,r⟩ := parts i (f (some a)) (f c)
    exact ⟨some k,diff _ _ l,by simp,diff _ _ r⟩
  obtain ⟨k,l,r⟩ := parts i a b
  exact ⟨some k,by simpa,by simpa,by simp at q; simp [q]⟩

abbrev color (I J : Type) (n : Nat) : Node I J n → Paint I :=
  fun x => match x with
    | .anchor _ c _ => c
    | .gate g => pin (tag g)
noncomputable abbrev graph (n : Nat) (F : Scheme I J) (on : Prop) : Dig (Node I J n) :=
  adj (net n F on)
def member (n : Nat) (F : Scheme I J) (on : Prop) (t : Level I) :=
  core (color I J n) (graph n F on) t
abbrev probe (I J : Type) (n : Nat) : Node I J n := .gate root

theorem readout (i : I) (pt : Positive t) (x : Node I J n) :
    member n F on t x ↔ fits n t ∧ keep (run n F on t) x := by
  have e : color I J n = col (n:=n) (net n F on) := by
    funext x; cases x <;> rfl
  rw [member,e]
  by_cases l : fits n t
  · exact profile (parts i) pt (eval F on l) x
  exact ⟨fun h => (l (ProfileLogic.bounded (parts i) pt h)).elim,fun h => (l h.1).elim⟩

theorem change (i : I) (pt : Positive t) (x : Node I J n) :
    (member n F True t x ∧ ¬member n F False t x) ↔
      x = probe I J n ∧ ∃ f : I → Value n, legal F f ∧ t = encode f := by
  rw [readout i pt,readout i pt]
  constructor
  · rintro ⟨⟨l,m⟩,q⟩
    have h := fun u => q ⟨l,u⟩
    rcases x with ⟨s,c,a⟩|g
    · exact (h m).elim
    cases g
    · exact ⟨rfl,(decode pt l).mp ⟨m.1,fun b => h ⟨m.1,.inl b⟩⟩⟩
    all_goals exact (h m).elim
  · rintro ⟨rfl,f,u,rfl⟩
    obtain ⟨m,q⟩ := (decode (F:=F) (positive f) (bounded f)).mpr ⟨f,u,rfl⟩
    exact ⟨⟨bounded f,m,.inr trivial⟩,fun h => q (h.2.2.resolve_right id)⟩

theorem edit (F : Scheme I J) (x y : Node I J n) :
    graph n F True x y ↔ graph n F False x y ∨
      (x = .gate root ∧ y = .gate switch) ∨ (x = .gate switch ∧ y = .gate root) := by
  rcases x with _|g <;> rcases y with _|h
  · simp [graph,adj]
  · simp [graph,adj,net,allow]
  · simp [graph,adj,net,allow]
  · cases g <;> cases h <;> simp [graph,adj,net,connect]

theorem mono (F : Scheme I J) (x y : Node I J n) :
    graph n F False x y → graph n F True x y := fun e => (edit _ _ _).mpr (.inl e)

theorem frontier (i : I) {f : I → Value n} (p : legal F f)
    (h : ∀ c, encode f c ≤ t c) (m : member n F True t (probe I J n)) :
    t = encode f := by
  have pt : Positive t := fun c => Nat.lt_of_lt_of_le (positive f c) (h c)
  have q : ¬member n F False t (probe I J n) := by
    rintro ⟨S,u,g⟩
    apply ((change (F:=F) i (positive f) (probe I J n)).mpr ⟨rfl,f,p,rfl⟩).2
    exact ⟨S,u,fun x v c r => BlockTools.weaken (h c) (g _ v _ r)⟩
  obtain ⟨_,j,_,rfl⟩ := (change i pt _).mp ⟨m,q⟩
  exact congrArg encode (anti h).symm

theorem strictFace (i : I) {f : I → Value n} (p : legal F f)
    (pt : Positive t) (h : ∀ c, t c ≤ encode f c) (q : t ≠ encode f) :
    member n F False t (probe I J n) := by
  obtain ⟨⟨S,u,g⟩,_⟩ := (change (F:=F) i (positive f) (probe I J n)).mpr ⟨rfl,f,p,rfl⟩
  have m : member n F True t (probe I J n) :=
    ⟨S,u,fun x v c r => BlockTools.weaken (h c) (g _ v _ r)⟩
  apply Classical.byContradiction
  intro w
  obtain ⟨_,j,_,rfl⟩ := (change i pt _).mp ⟨m,w⟩
  exact q (congrArg encode (anti h))

theorem eqcol (n : Nat) (F : Scheme I J) (b : Prop) :
    color I J n = col (n:=n) (net n F b) := by funext x; cases x <;> rfl
end ProfileCode
