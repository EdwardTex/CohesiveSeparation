import Std

namespace RoleParity

-- none = no role, some i = the sole role received.
variable {A : Type} {r : A → A → A → Option Bool} {S : A → Bool → Prop}

def Opp (u v : Option Bool) := ∃ j, u = some j ∧ v = some (!j)

structure Closed (r : A → A → A → Option Bool) (S : A → Bool → Prop) : Prop where
  sym : ∀ a b c, r a b c = r a c b
  used : ∀ a i, ∃ b c, r a b c = some i
  seed : ∃ a i, S a i
  next : ∀ {a i b c j}, S a i → r a b c = some i → r c a b ≠ some j → S c j

-- Negations of the two unit switch tests on a closed component.
structure Blocked (r : A → A → A → Option Bool) (S : A → Bool → Prop)
    : Prop extends Closed r S where
  side : ∀ {a i b c z}, S a i → r a b c = some i → r a z c ≠ some i →
    Opp (r c a b) (r c a z)
  middle : ∀ {a i b c j d e}, S a i → r a b c = some i →
    r c a b = some j → r c d e = some (!j) →
    ∀ t, Opp (r t a b) (r t d e)

theorem diff {i : Bool} : (some i : Option Bool) ≠ some (!i) := by cases i <;> decide

theorem cut (h : Closed r S) (a : A) (i : Bool) :
    ∃ b c z, r a b c = some i ∧ r a z c ≠ some i := by
  obtain ⟨b,c,p⟩ := h.used a i
  obtain ⟨z,d,t⟩ := h.used a (!i)
  by_cases v : r a z c = some i
  · exact ⟨c,z,d,(h.sym _ _ _).trans v,by rw [h.sym,t]; exact Ne.symm diff⟩
  exact ⟨b,c,z,p,v⟩

theorem both (h : Blocked r S) : ∃ a, ∀ i, S a i := by
  obtain ⟨a,i,s⟩ := h.seed
  have done : S a (!i) → ∃ a, ∀ i, S a i := by
    intro t
    exact ⟨a,by cases i <;> intro j <;> cases j <;> assumption⟩
  by_cases u : S a (!i)
  · exact done u
  have n : ∀ b, r a a b ≠ some i := by
    intro b p
    exact u (h.next s ((h.sym a b a).trans p) (p ▸ diff))
  obtain ⟨b,c,p⟩ := h.used a i
  obtain ⟨j,t,v⟩ := h.side s p (n c)
  obtain ⟨l,x,y⟩ := h.middle s p t v a
  cases i <;> cases l <;> first | exact ((n b) x).elim | exact ((n a) y).elim

-- A boundary of a view forces a reverse contact from the opposite role.
theorem reverseContact (h : Blocked r S) {a b c z : A} {i : Bool}
    (s : S a i) (p : r a b c = some i) (n : r a z c ≠ some i) :
    r a z c = some (!i) ∧ ∃ j, S c j ∧ r c z a = some j := by
  obtain ⟨j,t,u⟩ := h.side s p n
  have q : S c (!j) := h.next s p (by rw [t]; exact diff)
  have e := (h.sym c z a).trans u
  obtain ⟨l,d,f⟩ := h.side q e (z:=b) (by rw [h.sym,t]; exact diff)
  rw [h.sym] at d f
  refine ⟨?_,!j,q,e⟩
  have eq := Option.some.inj (f.symm.trans p)
  rw [d,← eq,Bool.not_not]

theorem complete (h : Blocked r S) {a : A} (s : ∀ i, S a i) (b c : A) :
    ∃ i, r a b c = some i := by
  have line : ∀ x y z i, r a x y = some i → ∃ j, r a z y = some j := by
    intro x y z i p
    by_cases t : r a z y = some i
    · exact ⟨i,t⟩
    exact ⟨!i,(reverseContact h (s i) p t).1⟩
  obtain ⟨x,y,p⟩ := h.used a true
  obtain ⟨i,q⟩ := line x y c true p
  exact line y c b i ((h.sym _ _ _).trans q)

theorem transfer (h : Blocked r S) {a : A} {i : Bool} (s : S a i) (t : A) :
    ∃ j, ∀ b c, r a b c = some i → r t b c = some j := by
  obtain ⟨b,c,z,p,n⟩ := cut h.toClosed a i
  obtain ⟨e,j,q,u⟩ := reverseContact h s p n
  have w := (h.sym a c z).trans e
  have all : ∀ d f, r a d f = some i → Opp (r t c z) (r t d f) := by
    intro d f v
    exact h.middle q u w (by simpa using v) t
  obtain ⟨l,f,_⟩ := all b c p
  refine ⟨!l,?_⟩
  intro d g v
  obtain ⟨k,x,y⟩ := all d g v
  rw [y,Option.some.inj (x.symm.trans f)]

theorem common (h : Blocked r S) {a : A} (s : ∀ i, S a i) :
    ∃ f : A → A → Bool, (∀ b c, f b c = f c b) ∧
      ∃ flip : A → Bool, ∀ t b c, r t b c = some (flip t ^^ f b c) := by
  classical
  let f := fun b c => Classical.choose (complete h s b c)
  have F : ∀ b c, r a b c = some (f b c) :=
    fun b c => Classical.choose_spec (complete h s b c)
  let j := fun t i => Classical.choose (transfer h (s i) t)
  have J : ∀ t i b c, r a b c = some i → r t b c = some (j t i) :=
    fun t i => Classical.choose_spec (transfer h (s i) t)
  have all : ∀ t b c, r t b c = some (j t (f b c)) :=
    fun t b c => J t _ _ _ (F b c)
  have surj : ∀ t i, ∃ l, j t l = i := by
    intro t i
    obtain ⟨b,c,p⟩ := h.used t i
    exact ⟨f b c, Option.some.inj ((all t b c).symm.trans p)⟩
  refine ⟨f,fun b c => Option.some.inj ((F b c).symm.trans
    ((h.sym _ _ _).trans (F c b))), fun t => j t false,?_⟩
  intro t b c
  obtain ⟨l,p⟩ := surj t (!(j t false))
  rw [all]
  cases l
  · simp at p
  · cases f b c <;> simp [p]

theorem parity (h : Blocked r S) :
    ∃ bit flip : A → Bool, (∀ i, ∃ u, bit u = i) ∧
      ∀ a b c, r a b c = some (flip a ^^ (bit b ^^ bit c)) := by
  obtain ⟨a,s⟩ := both h
  obtain ⟨f,sym,w,e⟩ := common h s
  have every : ∀ c, ∃ i, S c i := by
    intro c
    obtain ⟨i,p⟩ := complete h s a c
    exact ⟨!(w c ^^ f a a),h.next (s i) p (by rw [e]; exact diff)⟩
  have change : ∀ b z c t, f b c ≠ f z c → f b t ≠ f z t := by
    intro b z c t dif eq
    obtain ⟨i,u⟩ := every t
    have no : ¬ Opp (r c t b) (r c t z) := by
      rw [e,e,sym t b,sym t z,eq]
      rintro ⟨j,p,q⟩
      exact diff (p.symm.trans q)
    have no' : ¬ Opp (r c t z) (r c t b) := by
      rw [e,e,sym t b,sym t z,eq]
      rintro ⟨j,p,q⟩
      exact diff (p.symm.trans q)
    have split : (r t b c = some i ∧ r t z c ≠ some i) ∨
        (r t z c = some i ∧ r t b c ≠ some i) := by
      rw [e,e]
      cases i <;> cases w t <;> cases h1 : f b c <;> cases h2 : f z c <;>
        simp_all only [ne_eq, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
          Option.some.injEq, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
          not_true_eq_false, and_self, or_true, true_or]
    rcases split with p|p
    · exact no (h.side u p.1 p.2)
    · exact no' (h.side u p.1 p.2)
  have form : ∀ b c, f b c = (f a a ^^ (f b a ^^ f c a)) := by
    intro b c
    by_cases g : f b a = f a a
    · have x : f b c = f a c :=
        Classical.byContradiction fun n => change b a c a n g
      rw [x,sym a c,g]
      cases f a a <;> cases f c a <;> rfl
    have x := change b a a c g
    rw [sym a c] at x
    revert g x
    cases f a a <;> cases f c a <;> cases f b a <;> cases f b c <;> decide
  refine ⟨fun b => f b a,fun t => w t ^^ f a a,?_,?_⟩
  · obtain ⟨b,c,z,p,n⟩ := cut h.toClosed a true
    have neq : f b c ≠ f z c := by
      intro t
      rw [e,t,← e] at p
      exact n p
    have d := change b z c a neq
    intro i
    by_cases y : f b a = i
    · exact ⟨b,y⟩
    refine ⟨z,?_⟩
    change f z a = i
    revert d y
    cases f b a <;> cases f z a <;> cases i <;> decide
  · intro t b c
    change r t b c = some ((w t ^^ f a a) ^^ (f b a ^^ f c a))
    rw [e,form b c,Bool.xor_assoc]

end RoleParity
