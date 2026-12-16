import CoreForest

namespace ForestLoss
open TraceUnion ProbePalette CoreForest

variable {V : Type} {U B G D : Host V} {j l a : Nat}

-- U is the starting graph, B the undeletable records.
def keep (U B : Host V) (a : Nat) : Host V :=
  fun e => B e ∨ (U e ∧ entire U a e)

def allowedDown (U B : Host V) (R : Nat → Prop) :=
  ∀ j, R j → ∀ a, j < a → ¬ R a → hit (keep U B a) U j

theorem lower (h : atLevel U j (V := V) x) (l : a ≤ j) : atLevel U a x := by
  obtain ⟨W,s,t⟩ := h
  exact ⟨W,fun v m => BlockTools.weaken l (s v m),t⟩

theorem stable (gap : ¬hit G U a) (v : V) (old : atLevel U a v) : atLevel G a v := by
  obtain ⟨W,s,t⟩ := old
  exact Classical.byContradiction (fun n => gap ⟨W,s,v,t,n⟩)

theorem anti (small : sub D G) (h : hit G U l) : hit D U l := by
  obtain ⟨W,s,v,m,n⟩ := h
  refine ⟨W,s,v,m,?_⟩
  rintro ⟨T,g,t⟩
  apply n
  refine ⟨T,?_,t⟩
  intro x u
  apply BlockTools.mono _ (g x u)
  exact fun e p => ⟨small e p.1,p.2⟩

theorem transfer (d : ∀ e, G e → D e ∨ entire D j e)
    (h : hit D U j) : hit G U j := by
  obtain ⟨W,s,x,m,t⟩ := h
  by_cases b : atLevel G j x
  · obtain ⟨T,g,n⟩ := b
    have y : hit D G j := ⟨T,g,x,n,t⟩
    have z : hit D D j := inside (fun _ v => v) d y
    obtain ⟨A,f,v,u,w⟩ := z
    exact (w ⟨A,f,u⟩).elim
  exact ⟨W,s,x,m,b⟩

theorem separator (lo : sub B G) (h : hit G U j)
    (lt : j < a) (gap : ¬hit G U a) : hit (keep U B a) U j := by
  refine transfer ?_ h
  rintro e (b|⟨_,s⟩)
  · exact Or.inl (lo e b)
  exact Or.inr (fun v m => lower (stable gap v (s v m)) (by omega))

theorem first (xs : List (Edge V)) (base : sub B G) (up : sub G U)
    (gap : ¬hit G U j) (reach : hit (keep U B a) U j)
    (todo : ∀ e, G e → ¬B e → entire U j e → ¬entire U a e → e ∈ xs) :
    ∃ D, sub B D ∧ sub D G ∧ hit D U j ∧
      ∀ l, (a ≤ l ∨ l < j) → hit D U l → hit G U l := by
  classical
  induction xs generalizing G with
  | nil =>
    exfalso
    obtain ⟨W,s,x,m,n⟩ := reach
    obtain ⟨T,g,t⟩ := stable gap x ⟨W,s,m⟩
    apply n
    refine ⟨T,?_,t⟩
    intro y h
    apply BlockTools.mono _ (g y h)
    rintro e ⟨p,b,d⟩
    refine ⟨?_,b,d⟩
    by_cases r : B e
    · exact Or.inl r
    have all : entire U j e := by
      intro z l
      refine ⟨T,?_,d z l⟩
      intro v u
      apply BlockTools.mono _ (g v u)
      exact fun f a => ⟨up f a.1,a.2⟩
    exact Or.inr ⟨up e p,Classical.byContradiction (fun q => List.not_mem_nil (todo e p r all q))⟩
  | cons e xs ih =>
    by_cases use : G e ∧ ¬B e ∧ entire U j e ∧ ¬entire U a e
    · let H : Host V := fun f => G f ∧ f ≠ e
      have low : sub B H := fun f b => ⟨base f b,fun r => use.2.1 (r ▸ b)⟩
      have high : sub H G := fun _ s => s.1
      have back : ∀ l, (a ≤ l ∨ l < j) → hit H U l → hit G U l := by
        intro l side h
        rcases side with big|lt
        · obtain ⟨W,s,v,t,n⟩ := h
          refine ⟨W,s,v,t,?_⟩
          rintro ⟨A,q,u⟩
          apply n
          refine ⟨A,?_,u⟩
          intro x m
          apply BlockTools.mono _ (q x m)
          rintro f ⟨p,b,d⟩
          refine ⟨⟨p,?_⟩,b,d⟩
          rintro rfl
          apply use.2.2.2
          intro w z
          apply lower (j := l) _ big
          refine ⟨A,?_,d w z⟩
          intro y c
          apply BlockTools.mono _ (q y c)
          exact fun g r => ⟨up g r.1,r.2⟩
        -- The former j-core remains viable at l after one deletion.
        have lift : entire H l e := by
          intro y m
          obtain ⟨T,g,b⟩ := stable gap y (use.2.2.1 y m)
          have loss1 : loss G H e := fun f r =>
            if c : f = e then Or.inr c else Or.inl ⟨r,c⟩
          exact ⟨T,fun x z => drop g (fun _ k => k) loss1 lt z,b⟩
        exact transfer (fun f r =>
          if c : f = e then Or.inr (c.symm ▸ lift) else Or.inl ⟨r,c⟩) h
      by_cases win : hit H U j
      · exact ⟨H,low,high,win,back⟩
      have rem : ∀ f, H f → ¬B f → entire U j f → ¬entire U a f → f ∈ xs :=
        fun f h b y n => (List.mem_cons.mp (todo f h.1 b y n)).resolve_left h.2
      obtain ⟨D,b,d,w,z⟩ := ih low (fun f t => up f t.1) win rem
      exact ⟨D,b,fun f t => high f (d f t),w,fun l m h => back l m (z l m h)⟩
    · apply ih base up gap
      intro f u t y n
      rcases List.mem_cons.mp (todo f u t y n) with rfl|r
      · exact (use ⟨u,t,y,n⟩).elim
      exact r

theorem nextGap {R : Nat → Prop} {n : Nat} (bound : ∀ i, R i → i < n)
    (j : Nat) : ∃ a, j < a ∧ ¬R a ∧ ∀ i, j < i → i < a → R i := by
  have h : ∀ d k, n ≤ k+d → ∃ a, k ≤ a ∧ ¬R a ∧ ∀ i, k ≤ i → i < a → R i := by
    intro d
    induction d with
    | zero =>
      intro k l
      exact ⟨k,by omega,fun t => by have := bound k t; omega,fun _ _ _ => by omega⟩
    | succ d ih =>
      intro k l
      by_cases g : R k
      · obtain ⟨a,u,v,t⟩ := ih (k+1) (by omega)
        refine ⟨a,by omega,v,?_⟩
        intro i x y
        by_cases e : i = k
        · exact e.symm ▸ g
        exact t i (by omega) y
      exact ⟨k,by omega,g,fun _ _ _ => by omega⟩
  exact h n (j+1) (by omega)

theorem build (xs : List (Edge V)) (base : sub B U)
    (finite : ∀ e, U e → B e ∨ e ∈ xs) {R : Nat → Prop} (ok : allowedDown U B R)
    (n : Nat) (bound : ∀ i, R i → i < n) :
    ∃ G, sub B G ∧ sub G U ∧ ∀ i, hit G U i ↔ R i := by
  have path : ∀ d j, n ≤ j+d →
      ∃ G, sub B G ∧ sub G U ∧ ∀ i, hit G U i ↔ R i ∧ j ≤ i := by
    intro d
    induction d with
    | zero =>
      intro j h
      refine ⟨U,base,fun _ p => p,?_⟩
      intro i
      constructor
      · rintro ⟨W,s,x,m,t⟩
        exact (t ⟨W,s,m⟩).elim
      rintro ⟨t,l⟩
      have := bound i t
      omega
    | succ d ih =>
      intro j h
      obtain ⟨G,b,u,e⟩ := ih (j+1) (by omega)
      by_cases t : R j
      · obtain ⟨a,l,g,v⟩ := nextGap bound j
        have gap : ¬hit G U j := fun p => by have := ((e _).mp p).2; omega
        obtain ⟨D,p,q,w,z⟩ := first xs b u gap (ok j t a l g)
          (fun f s r _ _ => (finite f (u f s)).resolve_left r)
        refine ⟨D,p,fun f r => u f (q f r),?_⟩
        intro i
        by_cases m : i = j
        · subst i
          exact iff_of_true w ⟨t,by omega⟩
        constructor
        · intro y
          by_cases k : a ≤ i ∨ i < j
          · obtain ⟨r,s⟩ := (e i).mp (z i k y)
            exact ⟨r,by omega⟩
          exact ⟨v i (by omega) (by omega),by omega⟩
        exact fun y => anti q ((e i).mpr ⟨y.1,by omega⟩)
      refine ⟨G,b,u,?_⟩
      intro i
      rw [e]
      constructor
      · exact fun y => ⟨y.1,by omega⟩
      rintro ⟨y,l⟩
      have : i ≠ j := fun m => t (m ▸ y)
      exact ⟨y,by omega⟩
  obtain ⟨G,b,u,h⟩ := path n 0 (by omega)
  exact ⟨G,b,u,fun i => by simpa using h i⟩

end ForestLoss
