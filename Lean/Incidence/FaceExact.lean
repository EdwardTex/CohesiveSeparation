import FaceCycles
import FaceParity

namespace FaceExact
open DeltaFamily FaceCount FaceProduct FaceBranch FaceLink FaceBuild FaceSlope Cone
open Mass (num)
variable {V : Type} {D : List V} {P F C : Family V} {E : SetOf V}
  {p w d q k n b : Nat}

/-- A lower bound on *every* feasible edited link, even without a global
    rank cap, together with a p-uniform host attaining it with a global cap. -/
def Lower (w d q k b : Nat) :=
  ∀ {V : Type} {D : List V} {E : SetOf V} {P : Family V},
    Ground D → hereditary P → limit D (d+q) (link P E) → bounded D w (link P E) →
    FaceShadow.feasible D E (num D E+d) (num D E+(d+q)) k P → Many b (birth P E)

def Exact (p w d q k b : Nat) := Lower w d q k b ∧ Realized p w d (d+q) k b

theorem excludes (l : Lower w d q k (b+1)) : ¬Realized p w d (d+q) k b := by
  rintro ⟨_,_,_,_,g,a,u,t,h,c,no⟩
  rw [← a] at t
  exact no (l g (FaceShadow.her u) (linkLimit t) h c)

theorem gain (l : Lower w d q k b) (g : Ground D) (her : hereditary P)
    (t : limit D (d+q) (link P E)) (h : bounded D w (link P E))
    (a : FaceBranch.gain P D E (num D E+d) (num D E+(d+q)) k) : Many b (birth P E) :=
  l g her t h (extract her a)

def cost (n : Nat) := (n+1)/2 + if n%4=2 then 1 else 0

theorem fits (n w : Nat) : cost n ≤ w ↔ n ≤ 2*w ∧ (n=2*w → n%4=0) := by
  unfold cost; split <;> omega

theorem assemble {n : Nat} (a : 4 ≤ n) : FaceRing.Ring n (cost n) := by
  by_cases t : n < 8
  · have h : n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · exact FaceCycles.four
    · exact FaceCycles.five
    · exact FaceCycles.six
    exact FaceCycles.seven
  have eq : cost (n-4)+2=cost n := by unfold cost; split <;> split <;> omega
  have p := FaceRing.plus (assemble (n:=n-4) (by omega)) FaceCycles.four
  rwa [eq,show n-4+4=n by omega] at p
termination_by n
decreasing_by omega

theorem ring (le : w ≤ p) (hw : 2 ≤ w) (h : cost (2*d+k) ≤ w)
    (l : 4 ≤ 2*d+k) (hq : d+k-2 ≤ q) : Realized p w d (d+q) k (2*d+k) := by
  have u := FaceRing.toBuild (assemble l) h
  have t := pad u (by omega) (by intros; omega) (q-(d+k-2))
  rw [show 2*d+k-2+(q-(d+k-2))=d+q by omega] at t
  exact realize t (by omega) le (by omega)

theorem sharp (hw : 2 ≤ w) (lt : w < d+k) (hd : 1 ≤ d) (hk : 3 ≤ k) (q : Nat) :
    Lower w d q k (if cost (2*d+k) ≤ w ∧ d+k-2 ≤ q then 2*d+k else 2*d+k+1) := by
  intro V D E P g her t h a
  have c := certificate.mp a
  obtain ⟨m,r⟩ := FaceJump.jump g (down her) t h hw lt hd hk c
  rw [FaceLink.count]
  split
  · exact m
  next no =>
    apply Classical.byContradiction
    intro bad
    obtain ⟨u,v⟩ := r.resolve_left bad
    exact no ⟨(fits _ _).mpr ⟨u,fun eq => FaceParity.parity g (down her) t h hw lt hd hk c eq bad⟩,v⟩

theorem jump (le : w ≤ p) (hw : 2 ≤ w) (lt : w < d+k) (hd : 1 ≤ d) (hk : 3 ≤ k) :
    Exact p w d q k (2*d+k) ↔ cost (2*d+k) ≤ w ∧ d+k-2 ≤ q := by
  have l : Lower w d q k (if cost (2*d+k) ≤ w ∧ d+k-2 ≤ q then 2*d+k else 2*d+k+1) := sharp hw lt hd hk q
  constructor
  · intro a
    apply Classical.byContradiction
    intro no
    rw [if_neg no] at l
    exact excludes l a.2
  intro h
  rw [if_pos h] at l
  exact ⟨l,ring le hw h.1 (by omega) h.2⟩

theorem two (hw : 2 ≤ w) (le : w ≤ p) (hq : 1 ≤ q) (d : Nat) :
    Exact p w d q 2 (rate (w-1) (d+1)) := by
  refine ⟨?_,upper (k:=2) hw le (by omega) hq d⟩
  intro V D E P g her t h a
  obtain ⟨C,⟨W,i⟩,ok,rel⟩ := FaceAnchor.preserve her a
  have u := FaceWidth.localCap (P:=P) (E:=E) (s:=num D E+(d+q)) g (by omega) (by rwa [show num D E+(d+q)-num D E=d+q by omega])
  have m := growBounded g (FaceAnchor.restrict her) (FaceWidth.localWidth h) u hw (by omega)
    (by decide : 2 ≤ 2) (fun _ j => (ok _ j).2) rel (reflSub E) ⟨W,i,(ok _ i).1⟩
  rw [show num D E+d+1-num D E=d+1 by omega] at m
  exact BlockTools.mono (fun _ j => birthIff.mpr
    ((FaceAnchor.maximalIff her).mp (u _ (ok _ j.1).2.1 (ok _ j.1).2.2))) m

theorem three (hw : 3 ≤ w) (le : w ≤ p) (hq : 2 ≤ q) (d : Nat) :
    Exact p w d q 3 (FaceRate.bound (w-1) q (d+2)) := by
  constructor
  · intro V D E P g her t h a
    have u := FaceWidth.localCap (P:=P) (E:=E) (s:=num D E+(d+q)) g (by omega) (by rwa [show num D E+(d+q)-num D E=d+q by omega])
    have m := FaceThree.localBound g hw (FaceAnchor.restrict her) (FaceWidth.localWidth h) u
      (by omega) (by omega) (by decide : 3 ≤ 3) (FaceAnchor.preserve her a)
    rw [show num D E+(d+q)-(num D E+d)=q by omega,show num D E+d-num D E=d by omega] at m
    exact BlockTools.mono (fun _ j => ((FaceAnchor.births her (reflSub E)).mp j).1) m
  unfold FaceRate.bound
  split
  next h =>
    rw [show 2*(w-1)+1=2*d+3 by omega]
    exact ring le (by omega) ((fits _ _).mpr (by omega)) (by omega) (by omega)
  exact upper (k:=3) (by omega) le (by omega) hq d

theorem length (s : Supported D C (d+1) k) (m : ¬Many (d+1+k+1) C)
    (A) (a : C A) : d+k ≤ num D A := by
  have hk := s.hk
  have one (x) (i : A x) (U T) (u : C U) (t : C T) (v : ¬U x) (w : ¬T x) : U=T := by
    apply Classical.byContradiction
    intro ne
    have b := basic (descend (x:=x) s ⟨_,a,i⟩)
    have r : Many 1 (fun W => W=T) := ⟨fun _ => T,fun _ => rfl,fun _ _ _ => by omega⟩
    have two : Many 2 (fun W => C W ∧ ¬W x) := by
      apply BlockTools.mono _ (BlockTools.addOne U r ne)
      rintro _ (rfl|rfl)
      · exact ⟨u,v⟩
      exact ⟨t,w⟩
    apply m
    rw [show d+1+k+1=d+k+2 by omega]
    exact FaceCube.join b two (fun _ p q => q.2 p.2) (fun _ p => p.1) (fun _ p => p.1)
  have other := UniformChange.remove (r:=d+k)
    (BlockTools.weaken (by omega) (basic s)) A
  have y : Many (d+k) A := by
    apply mapMany (fun U x => C U ∧ A x ∧ ¬U x) _ _ other
    · rintro U ⟨u,n⟩
      apply Classical.byContradiction
      intro no
      exact n (s.anti _ _ a u (fun _ i => Classical.byContradiction fun e => no ⟨_,i,u,i,e⟩)).symm
    exact fun _ _ x p q => one x p.2.1 _ _ p.1 q.1 p.2.2 q.2.2
  exact BlockTools.bound (xs:=MoonBound.inside D A) y (fun _ i => Mass.mem.mpr ⟨s.g.all _,i⟩)

theorem first (hd : 1 ≤ d) (hk : 2 ≤ k) (w q : Nat) :
    Lower w d q k (if k-1 ≤ q then d+k else d+k+1) := by
  intro V D E P g her t _ a
  obtain ⟨C,s,u⟩ := FaceJump.unpack g t hk (certificate.mp a)
  rw [FaceLink.count]
  apply BlockTools.mono (fun W c => (u W c).1)
  split
  · exact basic s
  next no =>
    apply Classical.byContradiction
    intro m
    obtain ⟨A,i⟩ := s.ne
    cases d with
    | zero => omega
    | succ d =>
      have b := length s m _ i
      have r := (u _ i).2
      omega

theorem wide (le : w ≤ p) (hw : d+k ≤ w) (hd : 1 ≤ d) (hk : 2 ≤ k) :
    Exact p w d q k (d+k) ↔ k-1 ≤ q := by
  have l : Lower w d q k (if k-1 ≤ q then d+k else d+k+1) := first hd hk w q
  constructor
  · intro a
    apply Classical.byContradiction
    intro n
    rw [if_neg n] at l
    exact excludes l a.2
  intro h
  rw [if_pos h] at l
  have u := pad (simplex (n:=d+k-1) (w:=w) (by omega)) (by omega) (by intros; omega) (q-(k-1))
  rw [show d+k-1+(q-(k-1))=d+q by omega,show d+k-1+1=d+k by omega] at u
  exact ⟨l,realize u (by omega) le (by omega)⟩

/-- The seven lines lose at most one extra row in total. Parallel
    copies of a perfect matching give each square row three omissions. -/
theorem plane (a : Nat) : FaceRing.Pattern (7+6*a) (7+4*a) (3+2*a) 3 1 := by
  induction a with
  | zero => exact FaceCycles.fano
  | succ a ih =>
    simp only [Nat.mul_succ,← Nat.add_assoc]
    exact FaceRing.plus ih FaceCycles.thick

theorem exceptional (le : w ≤ p) (hd : 1 ≤ d) (hk : 3 ≤ k)
    (eq : 2*d+k=2*w) (odd : w%2=1) (hq : 4+6*(w/2-1) ≤ d+q) :
    Exact p w d q k (2*d+k+1) := by
  have hw : 2 ≤ w := by omega
  have l : Lower w d q k (if cost (2*d+k) ≤ w ∧ d+k-2 ≤ q then 2*d+k else 2*d+k+1) :=
    sharp hw (by omega) hd hk q
  rw [if_neg (fun h => by have := (fits _ _).mp h.1; omega)] at l
  let a := w/2-1
  have h : 4+6*a ≤ d+q := hq
  have e : w=3+2*a := by dsimp [a]; omega
  have u := FaceRing.toBuild (plane a) (show 3+2*a ≤ w by omega)
  have t := pad u (by omega) (by intros; omega) (d+q-(4+6*a))
  rw [show 7+6*a-3+(d+q-(4+6*a))=d+q by omega,show 7+4*a=2*d+k+1 by omega] at t
  exact ⟨l,realize t (by omega) le (by omega)⟩
end FaceExact
