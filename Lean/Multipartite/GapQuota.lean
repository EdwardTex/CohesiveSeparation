import PartGap

namespace GapQuota
open DeltaFamily FaceCount Mass PartFaces Cone
variable {V I : Type} {P S : Family V} {D : List V} {c : V → I}
  {r s k : Nat} {X Y W : SetOf V} {J : SetOf I} {U : SetOf V} {v : V}

def covers (c : V → I) (W : SetOf V) (J : SetOf I) :=
  ∀ i, J i → ∃ z, W z ∧ c z = i

def quota (P : Family V) (D : List V) (r s : Nat) (c : V → I)
    (asks : SetOf V → SetOf I → Prop) (t : SetOf I → Nat) :
    Keyed.Graph (SetOf V) (SetOf I) (SetOf V) (SetOf V) :=
  ⟨fun X => P X ∧ num D X = r,asks,fun _ => t,
   fun X J K W => sub X W ∧ P W ∧ num D W = s ∧ K = W ∧ covers c W J,
   fun W Y => num D Y = r ∧ sub Y W⟩

variable {asks : SetOf V → SetOf I → Prop} {t : SetOf I → Nat}

def raw (P : Family V) (D : List V) (s : Nat) (c : V → I)
    (X : SetOf V) (J : SetOf I) (W : SetOf V) :=
  sub X W ∧ P W ∧ num D W = s ∧ covers c W J

theorem necessary (l : Keyed.live (quota P D r s c asks t) X)
    (j : asks X J) : Many (t J) (raw P D s c X J) := by
  apply BlockTools.mono _ ((Keyed.greatest _ l).2 J j)
  rintro K ⟨W,⟨i,p,n,e,w⟩,_⟩
  exact e.symm ▸ (show raw P D s c X J W from ⟨i,p,n,w⟩)

def top (c : V → I) (X : SetOf V) (J : SetOf I) := J = missing c X

noncomputable def probe (J : SetOf I) (k : Nat) (K : SetOf I) : Nat :=
  open scoped Classical in if K = J then k else 1

theorem unique (p : rainbow c W) (x : sub X W) (y : sub Y W)
    (same : missing c X = missing c Y) : X = Y := by
  have f (A B : SetOf V) (i : sub A W) (j : sub B W)
      (e : missing c A = missing c B) : sub A B := by
    intro z m
    apply Classical.byContradiction
    intro h
    have n : missing c B (c z) := fun a b q => h (p a z (j _ b) (i _ m) q ▸ b)
    exact (show missing c A (c z) from e.symm ▸ n) z m rfl
  exact antisym (f _ _ x y same) (f _ _ y x same.symm)

/-- A single high quota at the full witness rank reads a raw count. -/
theorem read (her : hereditary P) (proper : ∀ W, P W → rainbow c W)
    (all : ∀ W, P W → num D W = s → full c W)
    (p : P X) (n : num D X = r) (j : missing c X = J) :
    Keyed.live (quota P D r s c (top c) (probe J k)) X ↔
    Many k (fun W => sub X W ∧ P W ∧ num D W = s) := by
  constructor
  · intro l
    have m := necessary l (J:=J) j.symm
    simp only [probe,if_pos rfl] at m
    exact BlockTools.mono (fun _ u => ⟨u.1,u.2.1,u.2.2.1⟩) m
  intro m
  let R := fun W => sub X W ∧ P W ∧ num D W = s
  let T := fun Y => Y = X ∨ (num D Y = r ∧ ∃ W, R W ∧ sub Y W)
  have supp (Y W) (g : R W) (y : sub Y W) (K) :
      ∃ Z, (quota P D r s c (top c) (probe J k)).rule Y K W Z ∧
        sub ((quota P D r s c (top c) (probe J k)).dep Z) T :=
    ⟨W,⟨y,g.2.1,g.2.2,rfl,fun i _ => all W g.2.1 g.2.2 i⟩,
      fun _ u => .inr ⟨u.1,W,g,u.2⟩⟩
  refine ⟨T,?_,.inl rfl⟩
  rintro Y (rfl|⟨q,W,g,y⟩)
  · refine ⟨⟨p,n⟩,fun K a => ?_⟩
    have b : K = J := Eq.trans a j
    change Many (probe J k K) _
    rw [probe,if_pos b]
    exact BlockTools.mono (fun W g => supp _ W g g.1 K) m
  refine ⟨⟨her _ _ y g.2.1,q⟩,fun K a => ?_⟩
  change Many (probe J k K) _
  by_cases b : K = J
  · have z := unique (proper _ g.2.1) g.1 y (j.trans (b.symm.trans a))
    subst Y
    rw [probe,if_pos b]
    exact BlockTools.mono (fun W u => supp _ W u u.1 K) m
  rw [probe,if_neg b]
  exact Part.one (v:=W) (supp _ _ g y K)

/-- Single-color projection of any positive profile. -/
def spread (D : List V) (r : Nat) (c : V → I) (S : Family V) :=
  ∀ X, S X → ∀ i, missing c X i →
    ∃ z, c z = i ∧ ∀ Y, num D Y = r → sub Y (put X z) → S Y

theorem positive (pos : ∀ J, 0 < t J)
    (room : ∀ X, P X → num D X = r → ∀ i, missing c X i → ∃ J, asks X J ∧ J i) :
    spread D r c (Keyed.live (quota P D r s c asks t)) := by
  intro X l i m
  have g := Keyed.greatest X l
  obtain ⟨K,a,b⟩ := room X g.1.1 g.1.2 i m
  obtain ⟨_,W,⟨x,_,_,_,u⟩,h⟩ := Part.get (pos K) (g.2 K a)
  obtain ⟨z,w,e⟩ := u i b
  exact ⟨z,e,fun _ n j => h _ ⟨n,comp j (fun _ v =>
    v.elim (x _) (fun q => q.symm ▸ w))⟩⟩

variable (d : Ground D) (sizes : ∀ X, S X → num D X = r) (sp : spread D r c S)
  (escape : ∀ X, S X → ∃ i, ¬J i ∧ missing c X i)
include d sizes sp escape

theorem avoid {X : SetOf V} (x : X v) (a : ¬J (c v)) (l : S X) :
    ∃ Y, S Y ∧ Y v ∧ ∀ z, Y z → ¬J (c z) := by
  by_cases b : ∀ z, X z → ¬J (c z)
  · exact ⟨X,l,x,b⟩
  obtain ⟨z,g⟩ := Classical.not_forall.mp b
  obtain ⟨m,k⟩ := Classical.not_imp.mp g
  have hit := Classical.byContradiction k
  obtain ⟨i,f,n⟩ := escape X l
  obtain ⟨y,u,q⟩ := sp X l i n
  let Y := drop (put X y) z
  have eq : num D Y + 1 = num D (put X y) :=
    FrozenBound.minus d.nd _ _ (d.all z) (.inl m)
  rw [plus d _ (fun j => n _ j u),sizes _ l] at eq
  have e : Y v := ⟨.inl x,fun p => a (p.symm ▸ hit)⟩
  have dec : num D (fun w => Y w ∧ J (c w)) + 1 ≤ num D (fun w => X w ∧ J (c w)) := by
    apply Mass.strict (d.all z) ⟨m,hit⟩ (fun j => j.1.2 rfl)
    rintro w _ ⟨⟨p,_⟩,j⟩
    exact ⟨p.resolve_right (fun t => f (u ▸ (t ▸ j : J (c y)))),j⟩
  exact avoid (X:=Y) e a (q _ (by omega) (fun _ j => j.1))
termination_by num D (fun w => X w ∧ J (c w))

/-- If J overflows, even private points of colors in J disappear,
    provided one unshared color remains outside J. -/
theorem exclude (fail : ∀ X, S X → ∀ v, X v → U v → (∀ z, X z → ¬J (c z)) → False)
    (exit : ∃ i, ¬J i ∧ ∀ X, S X → ∀ v, X v → U v →
      ∃ z, U z ∧ c z = i ∧ (X z ∨ ∀ Y, num D Y = r → sub Y (put X z) → S Y))
    (p : U v) (x : X v) (l : S X) : False := by
  obtain ⟨i,b,k⟩ := exit
  obtain ⟨z,u,e,q⟩ := k X l v x p
  have a : ¬J (c z) := fun w => b (e ▸ w)
  by_cases f : X z
  · obtain ⟨Z,w,g,t⟩ := avoid d sizes sp escape f a l
    exact fail _ w _ g u t
  let Y := drop (put X z) v
  have h : num D Y + 1 = num D (put X z) :=
    FrozenBound.minus d.nd _ _ (d.all v) (.inl x)
  rw [plus d _ f,sizes _ l] at h
  have y : Y z := ⟨.inr rfl,fun m => f (m.symm ▸ x)⟩
  obtain ⟨Z,w,g,t⟩ := avoid d sizes sp escape y a
    (q.resolve_left f Y (by omega) (fun _ j => j.1))
  exact fail _ w _ g u t

end GapQuota
