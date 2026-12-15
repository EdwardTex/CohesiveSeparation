import Flat
open Layers Flat
namespace DirectedFreeze
variable {V : Type} {G D : Rel V} {A B T L : List V}

def DMember (L : List V) (D : Rel V) (a b : Nat) (x : V) : Prop :=
  ∃ X, X x = true ∧ ∀ y, X y = true → dc L D a b X y = true

theorem mirrorCore (s : Sym G) (L : List V) (a b : Nat) (x : V) :
    DMember L G a b x ↔ Member L G (max a b) x := by
  have e : (fun i j => G j i) = G := by funext i j; exact s j i
  have eq : ∀ X y, dc L G a b X y = true ↔ core L G (max a b) X y = true := by
    intro X y
    unfold dc
    rw [e]
    simp only [core,Bool.and_eq_true,decide_eq_true_eq,Nat.max_le]
    exact ⟨fun h => ⟨h.1.1,h.2.2,h.1.2⟩, fun h => ⟨⟨h.1,h.2.2⟩,h.1,h.2.1⟩⟩
  simp only [DMember,Member,eq]

theorem mirrorStep (s : Sym G) (L : List V) (c f : Nat) :
    dir L c f G = und L (max c f) G := by
  funext x y
  have p : Cycle G x y = U G x y := by funext z; simp [Cycle,U,s z x,Bool.and_comm]
  have q : Flow G x y = U G x y := by
    funext z; simp only [Flow,U,s z x,s z y]; cases G x z <;> cases G y z <;> rfl
  simp only [dir,und,p,q,Nat.max_le]

def close (D : Rel V) : Rel V := fun x y => D x y || D y x
theorem closeSub (s : Sym G) (h : Sub D G) : Sub (close D) G := by
  intro x y m
  rcases Bool.or_eq_true_iff.mp m with e|e
  · exact h _ _ e
  · exact (s x y).trans (h _ _ e)

theorem mirrorTruss (s : Sym G) (L : List V) (c f : Nat) (x y : V) :
    InSome (dir L c f) G x y ↔ InUnd L (max c f) G x y := by
  constructor
  · rintro ⟨H,sub,ok,e⟩
    have sy : Sym (close H) := fun i j => Bool.or_comm _ _
    have incl : Sub H (close H) := fun _ _ p => Bool.or_eq_true_iff.mpr (.inl p)
    have w : Sub H (dir L c f (close H)) :=
      fun i j p => dMono _ _ _ _ _ incl i j (ok _ _ p)
    rw [mirrorStep sy] at w
    exact ⟨close H,sy,closeSub s sub,closeSub (symStep sy _ _) w,incl _ _ e⟩
  · rintro ⟨H,sy,sub,ok,e⟩
    exact ⟨H,sub,by rw [mirrorStep sy]; exact ok,e⟩

def Dense (L : List V) (D : Rel V) (k : Nat) : Prop :=
  ∀ x, k ≤ L.countP (D x) ∧ k ≤ L.countP (fun z => D z x)

theorem denseSupports (h : Dense L D k) (x y : V) :
    2*k ≤ L.length + L.countP (Cycle D x y) ∧
    2*k ≤ L.length + L.countP (Flow D x y) := by
  obtain ⟨a,b⟩ := h x
  have c := (h y).1
  constructor
  · exact Nat.le_trans (by omega : 2*k ≤ L.countP (D y) + L.countP (fun z => D z x))
      (inter (D y) (fun z => D z x) L)
  · have t := inter (D x) (D y) L
    have p : L.countP (fun z => D x z && D y z) ≤ L.countP (Flow D x y) :=
      countMono _ (fun _ m => Bool.or_eq_true_iff.mpr (.inr m))
    omega

theorem directedCore (h : Blocks G A B T) (sub : Sub D G)
    (hd : Dense (All A B T) D (B.length+T.length)) (a b : Nat) (x : V) :
    DMember (All A B T) D a b x ↔ max a b ≤ B.length+T.length := by
  constructor
  · rintro ⟨X,m,ok⟩
    rw [← coreFlat h _ x,← mirrorCore h.sym]
    refine ⟨X,m,fun y p => ?_⟩
    have w := ok y p
    simp only [dc,core,Bool.and_eq_true,decide_eq_true_eq] at w ⊢
    exact ⟨⟨p,Nat.le_trans w.1.2 (countMono _ fun z t => by
      simp only [Bool.and_eq_true] at t ⊢; exact ⟨sub y z t.1,t.2⟩)⟩,
      p,Nat.le_trans w.2.2 (countMono _ fun z t => by
      simp only [Bool.and_eq_true] at t ⊢; exact ⟨sub z y t.1,t.2⟩)⟩
  · intro le
    refine ⟨fun _ => true,rfl,fun y _ => ?_⟩
    obtain ⟨i,j⟩ := hd y
    simp [dc,core]
    exact ⟨Nat.le_trans (Nat.le_max_right a b) (Nat.le_trans le i),Nat.le_trans (Nat.le_max_left a b) (Nat.le_trans le j)⟩

theorem directedTruss (h : Blocks G A B T) (sub : Sub D G)
    (eq : A.length = B.length)
    (hd : Dense (All A B T) D (B.length+T.length)) (c f : Nat) (x y : V) :
    InSome (dir (All A B T) c f) D x y ↔ D x y = true ∧ max c f ≤ T.length := by
  constructor
  · rintro ⟨H,s,ok,e⟩
    have w : InSome (dir (All A B T) c f) G x y :=
      ⟨H,fun _ _ m => sub _ _ (s _ _ m),ok,e⟩
    rw [mirrorTruss h.sym,trussFlat h] at w
    exact ⟨s _ _ e,w.2⟩
  · rintro ⟨e,le⟩
    refine ⟨D,fun _ _ m => m,fun i j m => ?_,e⟩
    obtain ⟨p,q⟩ := denseSupports hd i j
    have l : (All A B T).length = A.length+B.length+T.length := by simp [All,Nat.add_assoc]
    exact Bool.and_eq_true_iff.mpr ⟨m,decide_eq_true (by omega)⟩

#print axioms mirrorCore
#print axioms mirrorTruss
#print axioms directedCore
#print axioms directedTruss
end DirectedFreeze
