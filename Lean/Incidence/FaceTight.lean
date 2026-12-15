import FaceTernary

namespace FaceTight
open DeltaFamily FaceCount FaceSlope FaceMix FaceColumns Cone FaceTernary
open FaceCube (used)
open FaceMass (many pin)
open Mass (num)
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C R : Family V}
  {d k n t : Nat} {a b c x y z u v : V} {X W : SetOf V}

def tight (C : Family V) := ∀ a b c, triple C a b c → ∀ W, C W → ¬W a → W b

theorem third (h : tight C) (q : triple C a b x) (g : triple C a b y) : col C x y := by
  have f {x y} (p : triple C a b x) (l : triple C a b y) (W) (m : C W) (i : W x) : W y :=
    Classical.byContradiction fun e => ban p m (h _ _ _ (swap (flip l)) W m e)
      (h _ _ _ (flip (swap (flip l))) W m e) i
  exact fun W m => ⟨f q g W m,f g q W m⟩

theorem grid (h : tight C) (q : triple C a b c) (g : triple C a u v)
    (i : ¬col C b u) (j : ¬col C b v) : cross C a b c u v := by
  have t (z) (w : used C z) (n : ¬col C b z) : occurs3 C a c z :=
    Classical.byContradiction fun f => n (third h (flip q) ⟨q.1,q.2.2.1,w,f⟩)
  exact ⟨Classical.byContradiction fun f => j (rev
      (third h g ⟨g.1,g.2.1,q.2.1,fun ⟨_,p,r,s,t⟩ => f ⟨_,p,r,t,s⟩⟩)),
    Classical.byContradiction fun f => i (rev
      (third h (flip g) ⟨g.1,g.2.2.1,q.2.1,fun ⟨_,p,r,s,t⟩ => f ⟨_,p,r,t,s⟩⟩)),
    t u g.2.1 i,t v g.2.2.1 j⟩

def stable (R : Family V) (a : V) := ∀ A B, R A → R B → (A a ↔ B a)
def safe (C R : Family V) (X : SetOf V) :=
  ∀ a b c, triple C a b c → X a → stable R b

theorem down (e : sub R C) (h : stable C a) : stable R a :=
  fun A B i j => h A B (e A i) (e B j)

theorem held (i : ∀ W, R W → W x) : stable R x :=
  fun _ _ p q => ⟨fun _ => i _ q,fun _ => i _ p⟩

theorem fixedSide (h : tight C) (l : ∀ x, ¬fork C x) (q : triple C a b c)
    (g : triple C a u v) (e : sub R C) (f : stable R b) (p : stable R c) : stable R u := by
  have t {x} (i : col C u x) (j : stable R x) : stable R u :=
    fun A B r s => ((i _ (e _ r)).trans (j _ _ r s)).trans (i _ (e _ s)).symm
  by_cases i : col C u b
  · exact t i f
  by_cases j : col C u c
  · exact t j p
  exact (l a ⟨_,_,_,_,g,q,grid h g q i j⟩).elim

theorem safePair (h : tight C) (l : ∀ x, ¬fork C x) (q : triple C a b c)
    (e : sub R C) (s : safe C R X) : safe C (pair R b c) (put (put X b) c) := by
  have r : sub (pair R b c) R := fun _ f => f.1
  have p : stable (pair R b c) a := by
    intro A B i j
    exact ⟨fun y => (ban q (e _ i.1) y i.2.1 i.2.2).elim,
      fun y => (ban q (e _ j.1) y j.2.1 j.2.2).elim⟩
  rintro x y z g ((i|rfl)|rfl)
  · exact down r (s _ _ _ g i)
  · exact fixedSide h l (swap q) g (comp r e) p (held fun _ f => f.2.2)
  exact fixedSide h l (swap (flip q)) g (comp r e) p (held fun _ f => f.2.1)

theorem vary (o : Ground Ω) (e : sub R C) (h : blocks C) (s : safe C R X)
    (j : ∀ W, R W → sub X W) (m : 2 ≤ num Ω R) :
    ∃ a b c, triple C a b c ∧ ¬X a ∧ ¬X b ∧ ¬X c := by
  obtain ⟨U,T,p,q,f⟩ := HubTruss.pair ((many o).mpr m)
  apply Classical.byContradiction
  intro no
  have side (A B) (i : R A) (k : R B) : sub A B := by
    intro x u
    apply Classical.byContradiction
    intro n
    obtain ⟨y,z,_,_,g⟩ := h B (e _ k) x ⟨_,e _ i,u⟩ n
    exact no ⟨_,_,_,g,fun l => n (j B k _ l),
      fun l => n ((s _ _ _ (swap g) l A B i k).mp u),
      fun l => n ((s _ _ _ (swap (flip g)) l A B i k).mp u)⟩
  exact f (antisym (side _ _ p q) (side _ _ q p))

theorem separate (u : dense C) (g : triple C a b c) : c ≠ b := by
  rintro rfl
  obtain ⟨W,p,i,j⟩ := u _ _ g.1 g.2.1
  exact ban g p i j j

theorem sizePair (g : Ground D) (u : dense C) (q : triple C a b c) (j : ¬X b) (i : ¬X c) :
    num D (put (put X b) c) = num D X + 2 := by
  rw [plus g _ (fun z => z.elim i (separate u q)),plus g _ j]

/-- A conflict already touched by the prefix is constant on this subfamily.
    Each genuinely new choice therefore consumes two fresh positions. -/
theorem capacity (g : Ground D) (o : Ground Ω) (bl : blocks C) (u : dense C)
    (h : tight C) (l : ∀ x, ¬fork C x) (e : sub R C) (s : safe C R X)
    (len : ∀ W, R W → sub X W ∧ num D W < num D X + 2*(n+1)) :
    num Ω R ≤ 3^n := by
  induction n using Nat.strongRecOn generalizing X R with
  | ind n ih =>
    by_cases m : 2 ≤ num Ω R
    case neg => have v : 0 < 3^n := Nat.pow_pos (by decide); omega

    obtain ⟨a,b,c,q,i,j,k⟩ := vary o e bl s (fun _ f => (len _ f).1) m
    have dec {a b c} (v : triple C a b c) (r : ¬X b) (t : ¬X c)
        (W) (p : pair R b c W) :
        sub (put (put X b) c) W ∧ num D (put (put X b) c) = num D X + 2 := by
      refine ⟨?_,sizePair g u v r t⟩
      rintro x ((w|rfl)|rfl)
      · exact (len _ p.1).1 _ w
      · exact p.2.1
      exact p.2.2
    cases n with
    | zero =>
      obtain ⟨W,p⟩ := HubTruss.pair ((many o).mpr m)
      have b' := p.choose_spec.1
      have lower {a b c} (v : triple C a b c) (r : ¬X b) (t : ¬X c) (w : pair R b c W) : False := by
        obtain ⟨z,y⟩ := dec v r t W w
        have := Mass.mono D (fun x _ => z x)
        have := (len W w.1).2
        omega
      by_cases t : W a
      · by_cases f : W b
        · exact (lower (swap (flip q)) i j ⟨b',t,f⟩).elim
        exact (lower (swap q) i k ⟨b',t,h _ _ _ (flip (swap q)) W (e _ b') f⟩).elim
      exact (lower q j k ⟨b',h _ _ _ q W (e _ b') t,h _ _ _ (flip q) W (e _ b') t⟩).elim
    | succ n =>
      have bound {a b c} (v : triple C a b c) (r : ¬X b) (t : ¬X c) : num Ω (pair R b c) ≤ 3^n := by
        apply ih n (by omega) (fun _ f => e _ f.1) (safePair h l v e s)
        intro W p
        obtain ⟨z,y⟩ := dec v r t W p
        exact ⟨z,by have := (len W p.1).2; omega⟩
      have f : num Ω R ≤ num Ω (pair R b c) + num Ω (pin R a) := by
        apply Mass.union Ω
        intro W _ p
        by_cases v : W a
        · exact .inr ⟨p,v⟩
        exact .inl ⟨p,h _ _ _ q W (e _ p) v,h _ _ _ (flip q) W (e _ p) v⟩
      have v : num Ω (pin R a) ≤ num Ω (pair R a b) + num Ω (pair R a c) := by
        apply Mass.union Ω
        intro W _ p
        by_cases w : W b
        · exact .inl ⟨p.1,p.2,w⟩
        exact .inr ⟨p.1,p.2,h _ _ _ (flip (swap q)) W (e _ p.1) w⟩
      have := bound q j k
      have := bound (swap q) i k
      have := bound (swap (flip q)) i j
      rw [Nat.pow_succ]
      omega
end FaceTight
