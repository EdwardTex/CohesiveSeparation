import PartFaces
import FaceBranch

/- Multiplicative birth bounds for several object types. The colors
   already represented in an active object may need to be exchanged. -/
namespace PartProduct
open PartFaces DeltaFamily FaceCount Mass Cone
variable {V I : Type} {c : V → I} {D : List V} {t : I → Nat}
  {E T X : SetOf V} {r : Nat} {P : Family V} {i : I} {L : List I}

def ways (t : I → Nat) : List I → Nat
  | [] => 1
  | j :: l => t j * ways t l

theorem positive (pos : Part.Positive t) (L : List I) : 0 < ways t L := by
  induction L with
  | nil => exact Nat.zero_lt_succ _
  | cons j _ ih => exact Nat.mul_pos (pos j) ih

def extendible (P : Family V) (D : List V) (r : Nat) (c : V → I) (t : I → Nat)
    (T : SetOf V) :=
  ∃ W, sub T W ∧ P W ∧ r ≤ num D W ∧
    ∀ Y, num D Y = r → sub Y W → atRank P D r c t Y

def spare (D : List V) (r : Nat) (c : V → I) :=
  ∀ X, num D X = r → ∃ j, missing c X j

theorem exchange (d : Ground D) (proper : ∀ W, P W → rainbow c W)
    (pos : Part.Positive t) (room : spare D r c) (a : sub T X)
    (h : atRank P D r c t X) (m : missing c T i) :
    ∃ Y, sub T Y ∧ atRank P D r c t Y ∧ missing c Y i := by
  by_cases q : ∃ v, X v ∧ c v = i
  · obtain ⟨v,p,b⟩ := q
    have l := (Keyed.greatest _ h).1
    obtain ⟨j,k⟩ := room X l.2
    obtain ⟨z,f,u,o⟩ := Part.get (pos j) (supports h k)
    let Y := drop (put X z) v
    have nz : ¬X z := fun g => k _ g f
    have n : num D Y = r := by
      have e : num D Y + 1 = num D (put X z) :=
        FrozenBound.minus d.nd _ _ (d.all v) (.inl p)
      rw [plus d X nz,show num D X = r from l.2] at e
      omega
    refine ⟨Y,fun w t => ⟨.inl (a _ t),fun e => m _ (e ▸ t) b⟩,
      o Y n (fun _ g => g.1),?_⟩
    rintro w ⟨g,ne⟩ e
    exact ne (proper _ u _ _ g (.inl p) (e.trans b.symm))
  exact ⟨X,a,h,fun v p b => q ⟨v,p,b⟩⟩

theorem grow (d : Ground D) (proper : ∀ W, P W → rainbow c W)
    (pos : Part.Positive t) (room : spare D r c) (h : extendible P D r c t T)
    (small : num D T ≤ r) (m : missing c T i) :
    Many (t i) (fun v => c v = i ∧ extendible P D r c t (put T v)) := by
  obtain ⟨W,a,_,n,l⟩ := h
  obtain ⟨X,b,g,w⟩ := fill d a small n
  obtain ⟨Y,u,v,k⟩ := exchange d proper pos room b (l _ w g) m
  have y : num D Y = r := (Keyed.greatest _ v).1.2
  apply BlockTools.mono _ (supports v k)
  rintro z ⟨j,p,f⟩
  refine ⟨j,put Y z,fun _ q => q.elim (fun t => .inl (u _ t)) Or.inr,p,?_,f⟩
  rw [plus d _ (fun e => k _ e j),y]
  omega

theorem branches (d : Ground D) (her : hereditary P)
    (proper : ∀ W, P W → rainbow c W) (pos : Part.Positive t)
    (room : spare D r c) (h : extendible P D r c t T)
    (size : num D T + L.length ≤ r+1) (diff : L.Nodup)
    (out : ∀ i ∈ L, missing c T i) (e : sub E T) :
    Many (ways t L) (fun F => birth P E F ∧ sub T F) := by
  induction L generalizing T with
  | nil =>
    obtain ⟨W,a,p,_⟩ := h
    obtain ⟨m,g⟩ := NetDelta.complete her d.all p
    exact Part.one ⟨birthIff.mpr ⟨m,comp e (comp a g)⟩,comp a g⟩
  | cons j l ih =>
    rw [List.length_cons] at size
    obtain ⟨ne,uniq⟩ := List.nodup_cons.mp diff
    have missingJ := out j (by simp)
    obtain ⟨f,v,inj⟩ := grow d proper pos room h (by omega) missingJ
    let Q := fun (a : Fin (t j)) F => birth P E F ∧ sub (put T (f a)) F
    have many (a) : Many (ways t l) (Q a) := by
      apply ih (v a).2 _ uniq _ (fun _ z => .inl (e _ z))
      · rw [plus d _ (fun g => missingJ _ g (v a).1)]
        omega
      intro i w y b t'
      rcases b with b|rfl
      · exact out i (by simp [w]) _ b t'
      exact ne (((v a).1.symm.trans t') ▸ w)
    have dis (a b W) (g : Q a W) (q : Q b W) : a = b :=
      inj _ _ (proper W g.1.1.1 _ _ (g.2 _ (.inr rfl)) (q.2 _ (.inr rfl))
        ((v a).1.trans (v b).1.symm))
    apply BlockTools.mono _ (FaceBranch.multiply (positive pos l) many dis)
    rintro W ⟨a,g⟩
    exact ⟨g.1,fun _ m => g.2 _ (.inl m)⟩

theorem budget (d : Ground D) (her : hereditary P) (proper : ∀ W, P W → rainbow c W)
    (pos : Part.Positive t) (room : spare D r c) (er : num D E ≤ r)
    (g : changed P D r c t E) (size : num D E + L.length ≤ r+1)
    (diff : L.Nodup) (out : ∀ i ∈ L, missing c E i) :
    Many (ways t L) (birth P E) := by
  have b : single P E (fun _ => True) := fun _ _ _ _ _ => trivial
  obtain ⟨X,e,l⟩ := (PartFaces.cause d b er g).2
  have a := (Keyed.greatest _ l).1
  have n : num D X = r := a.2
  have h : extendible P D r c t E := by
    refine ⟨X,e,a.1,Nat.le_of_eq n.symm,?_⟩
    intro Y y s
    exact (FaceBranch.same d s (y.trans n.symm)).symm ▸ l
  exact BlockTools.mono (fun _ z => z.1) (branches d her proper pos room h size diff out (reflSub E))

end PartProduct
