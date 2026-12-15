import PartProduct

/- Equality and stability of the multipartite product bound.
   The common domain is defined by the edit, not supplied as a decomposition. -/
namespace PartRigid
open PartFaces PartProduct DeltaFamily FaceCount Mass Cone
open scoped Classical
variable {V I : Type} {c : V → I} {D : List V} {t : I → Nat}
  {E T X F : SetOf V} {r : Nat} {P : Family V} {i : I} {L : List I}
  {v w : V}

/-- Compatibility need only be pairwise inside the star of the edit. -/
def localFlag (P : Family V) (E : SetOf V) :=
  ∀ X : SetOf V, (∀ x y, X x → X y → ∃ W, P W ∧ sub E W ∧ W x ∧ W y) → P X

theorem ofFlag (p : ColorLayer.pairwise P) : localFlag P E := by
  intro X h
  apply p
  intro x y u v
  obtain ⟨W,g,_,a,b⟩ := h x y u v
  exact ⟨W,g,a,b⟩

structure Site (P : Family V) (D : List V) (r : Nat) (c : V → I)
    (t : I → Nat) (E : SetOf V) : Prop where
  ground : Ground D
  her : hereditary P
  proper : ∀ W, P W → rainbow c W
  flag : localFlag P E
  pos : Part.Positive t
  room : spare D r c
  large : num D E < r
  start : extendible P D r c t E

structure Pick (D : List V) (r : Nat) (c : V → I) (E : SetOf V) (L : List I) : Prop where
  len : num D E + L.length ≤ r+1
  uniq : L.Nodup
  away : ∀ i ∈ L, missing c E i

def used (P : Family V) (D : List V) (r : Nat) (c : V → I) (t : I → Nat)
    (E : SetOf V) (v : V) := extendible P D r c t (put E v)

def fiber (P : Family V) (D : List V) (r : Nat) (c : V → I) (t : I → Nat)
    (E : SetOf V) (i : I) (v : V) := c v = i ∧ used P D r c t E v

def atMost (n : Nat) (Q : SetOf V) := ¬Many (n+1) Q

theorem start (d : Ground D) (er : num D E ≤ r) (g : changed P D r c t E) :
    extendible P D r c t E := by
  obtain ⟨X,e,l⟩ := (PartFaces.cause d (F:=fun _ => True)
    (fun _ _ _ _ _ => trivial) er g).2
  have a := (Keyed.greatest _ l).1
  have n : num D X = r := a.2
  exact ⟨X,e,a.1,Nat.le_of_eq n.symm,fun Y y s =>
    (FaceBranch.same d s (y.trans n.symm)).symm ▸ l⟩

theorem down (h : extendible P D r c t T) (s : sub X T) : extendible P D r c t X := by
  obtain ⟨W,a,l⟩ := h
  exact ⟨W,comp s a,l⟩

theorem perm {K : List I} (p : L.Perm K) : ways t L = ways t K := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [ways,ih]
  | swap => simp only [ways,Nat.mul_left_comm]
  | trans _ _ a b => exact a.trans b

theorem force {U : Type} {A B : U → Prop} {n : Nat}
    (low : Many n A) (high : atMost n B) (incl : ∀ v, A v → B v) : sub B A := by
  intro x m
  apply Classical.byContradiction
  intro no
  exact high (BlockTools.mono (fun _ z => z.elim (fun e => e.symm ▸ m) (incl _))
    (BlockTools.addOne x low no))

variable (s : Site P D r c t E)
include s

theorem floor (a : missing c E i) : Many (t i) (fiber P D r c t E i) :=
  grow s.ground s.proper s.pos s.room s.start (Nat.le_of_lt s.large) a

/-- One additional used point costs another whole branch. -/
theorem extra (p : Pick D r c E L) (a : i ∈ L)
    (more : Many (t i+1) (fiber P D r c t E i)) :
    Many (ways t L + ways t (L.erase i)) (birth P E) := by
  have eq := List.perm_cons_erase a
  rw [perm eq,ways,←Nat.succ_mul]
  obtain ⟨ne,nd⟩ := List.nodup_cons.mp (eq.nodup p.uniq)
  have sz := p.len
  rw [eq.length_eq,List.length_cons] at sz
  obtain ⟨f,h,inj⟩ := more
  let Q := fun b W => birth P E W ∧ sub (put E (f b)) W
  have many (b) : Many (ways t (L.erase i)) (Q b) := by
    refine branches s.ground s.her s.proper s.pos s.room (h b).2 ?_ nd ?_ (fun _ x => .inl x)
    · rw [plus s.ground _ (fun u => p.away i a _ u (h b).1)]
      omega
    intro j l y m g
    rcases m with m|rfl
    · exact p.away _ (List.mem_of_mem_erase l) _ m g
    exact ne (((h b).1.symm.trans g) ▸ l)
  have dis (b d W) (m : Q b W) (u : Q d W) : b = d :=
    inj _ _ (s.proper _ m.1.1.1 _ _ (m.2 _ (.inr rfl)) (u.2 _ (.inr rfl))
      ((h b).1.trans (h d).1.symm))
  exact BlockTools.mono (fun _ z => z.elim (fun _ m => m.1))
    (FaceBranch.multiply (positive s.pos _) many dis)

theorem adjacent (h : used P D r c t E w) (ne : c w ≠ i)
    (a : missing c E i) (high : atMost (t i) (fiber P D r c t E i))
    (v' : fiber P D r c t E i v) : ∃ W, P W ∧ sub E W ∧ W w ∧ W v := by
  have n : num D (put E w) ≤ r := by
    have l := s.large
    by_cases b : E w
    · have e : put E w = E := antisym
        (fun _ m => m.elim id (fun q => q.symm ▸ b)) (fun _ m => .inl m)
      rw [e]
      omega
    rw [plus s.ground _ b]
    omega
  have m : missing c (put E w) i :=
    fun _ u e => u.elim (fun z => a _ z e) (fun q => ne (q ▸ e))
  have many := grow s.ground s.proper s.pos s.room h n m
  have g := force many high (fun _ u => ⟨u.1,down u.2
    (fun _ q => q.elim (fun j => .inl (.inl j)) Or.inr)⟩) _ v'
  obtain ⟨W,u,f,_⟩ := g.2
  exact ⟨W,f,fun _ m => u _ (.inl (.inl m)),u _ (.inl (.inr rfl)),u _ (.inr rfl)⟩

theorem complete (p : Pick D r c E L)
    (sat : ∀ j ∈ L, atMost (t j) (fiber P D r c t E j))
    (h : used P D r c t E w) (other : c w ∉ L)
    (m : extendible P D r c t T)
    (inside : ∀ z, T z → E z ∨ c z ∈ L) (e : sub E T) : P (put T w) := by
  obtain ⟨W,b,l,wl⟩ := m
  obtain ⟨U,a,g,ug⟩ := h
  have pair (v) (u : T v) : ∃ Z, P Z ∧ sub E Z ∧ Z w ∧ Z v := by
    rcases inside v u with q|q
    · exact ⟨U,g,fun _ t => a _ (.inl t),a _ (.inr rfl),a _ (.inl q)⟩
    exact adjacent s ⟨U,a,g,ug⟩ (fun o => other (o ▸ q))
      (p.away _ q) (sat _ q) ⟨rfl,⟨W,fun _ z =>
        z.elim (fun y => b _ (e _ y)) (fun o => o.symm ▸ b _ u),l,wl⟩⟩
  apply s.flag
  rintro x y (v|rfl) (u|rfl)
  · exact ⟨W,l,comp e b,b _ v,b _ u⟩
  · obtain ⟨Z,j,d,m,n⟩ := pair x v
    exact ⟨Z,j,d,n,m⟩
  · exact pair y u
  exact ⟨U,g,fun _ t => a _ (.inl t),a _ (.inr rfl),a _ (.inr rfl)⟩

/-- Every partial branch may be completed using an additional constraint
    on the facet, provided the constraint is attainable at each leaf. -/
theorem constrained {R : Family V} (p : Pick D r c E L)
    (finish : ∀ X, extendible P D r c t X → sub E X →
      (∀ z, X z → E z ∨ c z ∈ L) → ∃ F, birth P E F ∧ sub X F ∧ R F) :
    Many (ways t L) (fun F => birth P E F ∧ R F ∧
      ∀ j ∈ L, ∃ z, F z ∧ fiber P D r c t E j z) := by
  have gen (K : List I) (T) (ok : extendible P D r c t T) (e : sub E T)
      (sz : num D T + K.length ≤ r+1) (nd : K.Nodup)
      (subK : ∀ j ∈ K, j ∈ L) (m : ∀ j ∈ K, missing c T j)
      (inside : ∀ z, T z → E z ∨ c z ∈ L) :
      Many (ways t K) (fun F => birth P E F ∧ sub T F ∧ R F ∧
        ∀ j ∈ K, ∃ z, F z ∧ fiber P D r c t E j z) := by
    induction K generalizing T with
    | nil =>
      obtain ⟨F,b,g,u⟩ := finish T ok e inside
      exact Part.one ⟨b,g,u,by simp⟩
    | cons j l ih =>
      obtain ⟨ne,diff⟩ := List.nodup_cons.mp nd
      rw [List.length_cons] at sz
      have a := m j (by simp)
      obtain ⟨f,v,inj⟩ := grow s.ground s.proper s.pos s.room ok (by omega) a
      let Q := fun b F => birth P E F ∧ sub (put T (f b)) F ∧ R F ∧
        ∀ i ∈ l, ∃ z, F z ∧ fiber P D r c t E i z
      have many (b) : Many (ways t l) (Q b) := by
        refine ih _ (v b).2 (fun _ u => .inl (e _ u)) ?_ diff
          (fun i u => subK i (by simp [u])) ?_ ?_
        · rw [plus s.ground _ (fun h => a _ h (v b).1)]
          omega
        · rintro i g z (o|rfl) eq
          · exact m i (by simp [g]) z o eq
          exact ne (((v b).1.symm.trans eq) ▸ g)
        rintro z (o|rfl)
        · exact inside z o
        exact .inr ((v b).1.symm ▸ subK j (by simp))
      have dis (b d F) (g : Q b F) (q : Q d F) : b = d :=
        inj _ _ (s.proper _ g.1.1.1 _ _ (g.2.1 _ (.inr rfl)) (q.2.1 _ (.inr rfl))
          ((v b).1.trans (v d).1.symm))
      apply BlockTools.mono _ (FaceBranch.multiply (positive s.pos _) many dis)
      rintro F ⟨b,g⟩
      refine ⟨g.1,fun _ x => g.2.1 _ (.inl x),g.2.2.1,?_⟩
      intro i q
      rcases List.mem_cons.mp q with rfl|w
      · exact ⟨_,g.2.1 _ (.inr rfl),(v b).1,
          down (v b).2 (fun _ o => o.elim (fun h => .inl (e _ h)) Or.inr)⟩
      exact g.2.2.2 i w
  exact BlockTools.mono (fun _ q => ⟨q.1,q.2.2⟩)
    (gen L E s.start (reflSub _) p.len p.uniq (fun _ g => g) p.away (fun _ g => .inl g))

theorem through (p : Pick D r c E L)
    (sat : ∀ j ∈ L, atMost (t j) (fiber P D r c t E j))
    (h : used P D r c t E w) (other : c w ∉ L) :
    Many (ways t L) (fun F => birth P E F ∧ F w) := by
  apply BlockTools.mono (fun _ u => ⟨u.1,u.2.1⟩)
    (constrained (R:=fun F => F w) s p ?_)
  intro X m e inside
  obtain ⟨a,g⟩ := NetDelta.complete s.her s.ground.all (complete s p sat h other m inside e)
  exact ⟨_,birthIff.mpr ⟨a,fun _ v => g _ (.inl (e _ v))⟩,fun _ v => g _ (.inl v),
    g _ (.inr rfl)⟩

theorem satAt (p : Pick D r c E L) (cap : atMost (ways t L) (birth P E)) :
    ∀ j ∈ L, atMost (t j) (fiber P D r c t E j) := by
  intro j a more
  exact cap (BlockTools.weaken (Nat.add_le_add_left (positive s.pos _) _) (extra s p a more))

theorem allAt (p : Pick D r c E L) (cap : atMost (ways t L) (birth P E))
    (h : used P D r c t E w) (other : c w ∉ L) (b : birth P E F) : F w :=
  (force (through s p (satAt s p cap) h other) cap (fun _ u => u.1) _ b).2

theorem unit (p : Pick D r c E L) (cap : atMost (ways t L) (birth P E))
    (a : missing c E i) (other : i ∉ L) : t i = 1 := by
  obtain ⟨U,b,l,_⟩ := s.start
  obtain ⟨m,g⟩ := NetDelta.complete s.her s.ground.all l
  have act := floor s a
  obtain ⟨z,u⟩ := Part.get (s.pos _) act
  have h (y) (k : fiber P D r c t E i y) :=
    allAt s p cap k.2 (fun q => other (k.1 ▸ q)) (birthIff.mpr ⟨m,comp b g⟩)
  exact Nat.le_antisymm (BlockTools.single z act (fun y v =>
    s.proper _ m.1 _ _ (h y v) (h z u) (v.1.trans u.1.symm))) (s.pos i)

theorem every (p : Pick D r c E L) (cap : atMost (ways t L) (birth P E))
    (b : birth P E F) (u : F v) : used P D r c t E v := by
  by_cases a : c v ∈ L
  · have f := constrained (R:=fun _ => True) s p (by
      intro X h e _
      obtain ⟨W,m,l,_⟩ := h
      obtain ⟨i,j⟩ := NetDelta.complete s.her s.ground.all l
      exact ⟨_,birthIff.mpr ⟨i,comp e (comp m j)⟩,comp m j,trivial⟩)
    obtain ⟨z,q,k⟩ := (force f cap (fun _ t => t.1) _ b).2.2 _ a
    exact (s.proper _ b.1.1 _ _ q u k.1) ▸ k.2
  by_cases e : missing c E (c v)
  · obtain ⟨z,k⟩ := Part.get (s.pos _) (floor s e)
    have q := allAt s p cap k.2 (fun m => a (k.1 ▸ m)) b
    exact (s.proper _ b.1.1 _ _ q u k.1) ▸ k.2
  obtain ⟨z,k⟩ := Classical.not_forall.mp e
  obtain ⟨h,l⟩ := Classical.not_imp.mp k
  have eq := s.proper _ b.1.1 _ _ ((birthIff.mp b).2 _ h) u (Classical.byContradiction l)
  subst z
  exact down s.start (fun _ q => q.elim id (fun e => e.symm ▸ h))

theorem box (p : Pick D r c E L) (cap : atMost (ways t L) (birth P E))
    (inside : ∀ v, X v → P (put E v)) (rain : rainbow c X) : P X := by
  have get (v) (m : X v) : used P D r c t E v := by
    obtain ⟨a,g⟩ := NetDelta.complete s.her s.ground.all (inside v m)
    exact every s p cap (birthIff.mpr ⟨a,fun _ u => g _ (.inl u)⟩) (g _ (.inr rfl))
  apply s.flag
  intro v w f g
  have use := get v f
  have y := get w g
  by_cases q : c v ∈ L
  · by_cases a : c v = c w
    · have e := rain v w f g a
      exact ⟨_,inside v f,fun _ t => .inl t,.inr rfl,.inr e.symm⟩
    obtain ⟨Z,h,d,j,k⟩ := adjacent s y (Ne.symm a) (p.away _ q) (satAt s p cap _ q) ⟨rfl,use⟩
    exact ⟨Z,h,d,k,j⟩
  obtain ⟨W,m,l,_⟩ := y
  obtain ⟨a,b⟩ := NetDelta.complete s.her s.ground.all l
  have u := allAt s p cap use q (birthIff.mpr ⟨a,fun _ h => b _ (m _ (.inl h))⟩)
  exact ⟨_,a.1,fun _ t => b _ (m _ (.inl t)),u,b _ (m _ (.inr rfl))⟩


omit s in
/-- With at most r+1-|T| completions, every extendible W through T
    sits in a full facet. The thresholds need only be positive. -/
theorem fullCover (d : Ground D) (her : hereditary P) (proper : ∀ W, P W → rainbow c W)
    (pos : Part.Positive t) (room : spare D r c) {n : Nat}
    (sz : num D T + n ≤ r+1)
    (cap : atMost n (fun F => birth P E F ∧ sub T F))
    (e : sub E T) (a : sub T X) (live : extendible P D r c t X) :
    ∃ F, birth P E F ∧ sub X F ∧ full c F := by
  induction n generalizing T X with
  | zero =>
    obtain ⟨W,b,l,_⟩ := live
    obtain ⟨m,j⟩ := NetDelta.complete her d.all l
    have first := birthIff.mpr ⟨m,comp e (comp a (comp b j))⟩
    exact (cap (Part.one ⟨first,comp a (comp b j)⟩)).elim
  | succ n ih =>
    have ok := live
    obtain ⟨W,b,l,_⟩ := live
    obtain ⟨m,j⟩ := NetDelta.complete her d.all l
    have first := birthIff.mpr ⟨m,comp e (comp a (comp b j))⟩
    let U := fun v => ∀ F, birth P E F → sub T F → F v
    have advance (v) (h : ¬U v)
        (Y) (k : sub (put T v) Y) (y : extendible P D r c t Y) :
        ∃ F, birth P E F ∧ sub Y F ∧ full c F := by
      obtain ⟨F,z⟩ := Classical.not_forall.mp h
      obtain ⟨f,z⟩ := Classical.not_imp.mp z
      obtain ⟨p,z⟩ := Classical.not_imp.mp z
      have step : atMost n (fun G => birth P E G ∧ sub (put T v) G) := by
        intro many
        have no : ¬(birth P E F ∧ sub (put T v) F) := fun u => z (u.2 _ (.inr rfl))
        apply cap
        apply BlockTools.mono _ (BlockTools.addOne F many no)
        rintro G (rfl|u)
        · exact ⟨f,p⟩
        exact ⟨u.1,fun _ t => u.2 _ (.inl t)⟩
      have lim : num D (put T v) + n ≤ r+1 := by
        rw [plus d T (fun u => z (p _ u))]
        simpa only [Nat.add_assoc, Nat.add_comm 1 n] using sz
      exact ih lim step (fun _ u => .inl (e _ u)) k y
    by_cases all : ∀ v, X v → U v
    · by_cases ext : ∀ v, extendible P D r c t (put T v) → U v
      · refine ⟨_,first,comp b j,fun i => ?_⟩
        by_cases found : ∃ v, T v ∧ c v = i
        · obtain ⟨v,u,g⟩ := found
          exact ⟨v,j _ (b _ (a _ u)),g⟩
        have miss : missing c T i := fun v u g => found ⟨v,u,g⟩
        obtain ⟨v,u,h⟩ := Part.get (pos i) (grow d proper pos room (down ok a) (by omega) miss)
        exact ⟨v,ext v h _ first (comp a (comp b j)),u⟩
      obtain ⟨v,u⟩ := Classical.not_forall.mp ext
      obtain ⟨h,u⟩ := Classical.not_imp.mp u
      obtain ⟨F,f,k,r⟩ := advance v u _ (reflSub _) h
      exact ⟨F,f,fun x z => all x z _ f (fun _ y => k _ (.inl y)),r⟩
    obtain ⟨v,u⟩ := Classical.not_forall.mp all
    obtain ⟨h,u⟩ := Classical.not_imp.mp u
    have k : sub (put T v) X := fun _ z => z.elim (a _) (fun e => e.symm ▸ h)
    exact advance v u X k ok


omit s in
/-- At a single-color lower bound, a previously fixed point lies
    in every birth. This uses no pairwise completion property. -/
theorem saturatedThrough (d : Ground D) (her : hereditary P)
    (proper : ∀ W, P W → rainbow c W) (pos : Part.Positive t)
    (room : spare D r c) (h : extendible P D r c t T)
    (sz : num D T ≤ r) (e : sub E T) (m : missing c T i)
    (cap : atMost (t i) (birth P E)) (b : birth P E F) :
    sub T F ∧ ∃ z, F z ∧ c z = i := by
  obtain ⟨f,u,inj⟩ := grow d proper pos room h sz m
  have many : Many (t i) (fun R => birth P E R ∧ sub T R ∧ ∃ z, R z ∧ c z = i) := by
    have one (j) : ∃ R, birth P E R ∧ sub (put T (f j)) R := by
      obtain ⟨W,a,l,_⟩ := (u j).2
      obtain ⟨p,g⟩ := NetDelta.complete her d.all l
      exact ⟨_,birthIff.mpr ⟨p,fun _ v => g _ (a _ (.inl (e _ v)))⟩,comp a g⟩
    let R := fun j => Classical.choose (one j)
    have ok (j) : birth P E (R j) ∧ sub (put T (f j)) (R j) := Classical.choose_spec (one j)
    refine ⟨R,fun j => ⟨(ok j).1,fun _ v => (ok j).2 _ (.inl v),f j,
      (ok j).2 _ (.inr rfl),(u j).1⟩,?_⟩
    intro j k a
    have atK : R j (f k) := a.symm ▸ (ok k).2 _ (.inr rfl)
    exact inj _ _ (proper _ (ok j).1.1.1 _ _ ((ok j).2 _ (.inr rfl)) atK
      ((u j).1.trans (u k).1.symm))
  exact (force many cap (fun _ u => u.1) _ b).2

end PartRigid
