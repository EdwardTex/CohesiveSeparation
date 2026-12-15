import BlockTools

/- Private K_{2,K+1} blocks on a fixed set of marked matrix positions. -/
namespace ButterflyBlock
open Cone BlockTools
abbrev Mat (R C : Type) := R → C → Prop
variable {R C : Type} {k K : Nat} {G P : Mat R C}
abbrev Mark (P : Mat R C) := {e : R × C // P e.1 e.2}
abbrev Row (P : Mat R C) := Sum R (Mark P)
abbrev Col (P : Mat R C) (K : Nat) := Sum C (Mark P × Fin K)

def glue (P : Mat R C) (K : Nat) (G : Mat R C) : Mat (Row P) (Col P K)
  | .inl r, .inl c => G r c
  | .inl r, .inr (e,_) => r = e.val.1
  | .inr e, .inl c => c = e.val.2
  | .inr e, .inr (d,_) => e = d

def fly (G : Mat R C) (r : R) (c : C) (z : R × C) :=
  r ≠ z.1 ∧ c ≠ z.2 ∧ G r z.2 ∧ G z.1 c ∧ G z.1 z.2
def Feasible (G D : Mat R C) (k : Nat) :=
  (∀ r c, D r c → G r c) ∧ ∀ r c, D r c → Many k (fly D r c)
def atLevel (G : Mat R C) (k : Nat) (r : R) (c : C) :=
  ∃ D, Feasible G D k ∧ D r c

theorem sub {H : Mat R C} (h : ∀ r c, G r c → H r c) :
    ∀ r c, glue P K G r c → glue P K H r c := by
  rintro (r|e) (c|⟨d,i⟩) m
  · exact h _ _ m
  all_goals exact m

theorem flySub {H : Mat R C} (h : ∀ r c, G r c → H r c) {r : R} {c : C} {z : R × C}
    (p : fly G r c z) : fly H r c z :=
  ⟨p.1,p.2.1,h _ _ p.2.2.1,h _ _ p.2.2.2.1,h _ _ p.2.2.2.2⟩

theorem marked {r : R} {c : C} (m : P r c) :
    Many K (fly (glue P K G) (.inl r) (.inl c)) := by
  let e : Mark P := ⟨(r,c),m⟩
  exact ⟨fun i => (.inr e,.inr (e,i)),by simp [fly,glue,e],by simp⟩

def alt (e : Mark P) (i j : Fin K) : Col P K :=
  if j = i then .inl e.val.2 else .inr (e,j)

theorem altInj (e : Mark P) (i a b : Fin K) (h : alt e i a = alt e i b) : a = b := by
  unfold alt at h
  split at h <;> split at h <;> simp_all

theorem extend (le : k ≤ K) (inc : ∀ r c, P r c → G r c)
    (old : ∀ r c, G r c → P r c ∨ Many k (fly G r c)) :
    ∀ r c, glue P K G r c → Many k (fly (glue P K G) r c) := by
  rintro (r|e) (c|⟨d,i⟩) p
  · rcases old _ _ p with m|q
    · exact weaken le (marked m)
    · exact push (fun z => (.inl z.1,.inl z.2)) (by simp [Prod.ext_iff])
        (fun _ w => ⟨fun h => w.1 (Sum.inl.inj h),fun h => w.2.1 (Sum.inl.inj h),
          w.2.2⟩) q
  · change r = d.val.1 at p
    subst r
    apply weaken le
    refine ⟨fun j => (.inr d,alt d i j),?_,fun a b h => altInj d i a b (congrArg Prod.snd h)⟩
    intro j
    by_cases eq : j = i
    · simp [fly,alt,eq,glue,inc _ _ d.property]
    · simp [fly,alt,eq,Ne.symm eq,glue]
  · change c = e.val.2 at p
    subst c
    apply weaken le
    exact ⟨fun j => (.inl e.val.1,.inr (e,j)),by simp [fly,glue,inc _ _ e.property],by simp⟩
  · change e = d at p
    subst d
    apply weaken le
    refine ⟨fun j => (.inl e.val.1,alt e i j),?_,fun a b h => altInj e i a b (congrArg Prod.snd h)⟩
    intro j
    by_cases eq : j = i
    · simp [fly,alt,eq,glue,inc _ _ e.property]
    · simp [fly,alt,eq,Ne.symm eq,glue]

def cols (e : Mark P) (K : Nat) : List (Col P K) :=
  .inl e.val.2 :: (List.finRange K).map (fun i => .inr (e,i))

theorem localCol (e : Mark P) (c : Col P K)
    (m : glue P K G (.inr e) c) : c ∈ cols e K := by
  rcases c with c|⟨d,i⟩
  · change c = e.val.2 at m
    simp [cols,m]
  · change e = d at m
    subst d
    have mem : i ∈ List.finRange K := List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩
    simp [cols,mem]

theorem boundFly {D : Mat (Row P) (Col P K)} {r : Row P} {c : Col P K}
    (e : Mark P) (u : Row P) (m : c ∈ cols e K)
    (loc : ∀ z, fly D r c z → z.1 = u ∧ z.2 ∈ cols e K)
    (w : Many k (fly D r c)) : k ≤ K := by
  have a : Many k (fun d => c ≠ d ∧ d ∈ cols e K) := by
    apply mapMany (fun z d => z = (u,d)) _ _ w
    · rintro ⟨s,d⟩ f
      exact ⟨d,⟨f.2.1,(loc _ f).2⟩,Prod.ext (loc _ f).1 rfl⟩
    · exact fun _ _ _ h g => h.trans g.symm
  have b := bound (xs:=cols e K) (addOne c a (fun p => p.1 rfl)) (by
    rintro d (rfl|h)
    · exact m
    · exact h.2)
  simpa [cols] using b

theorem privateRow {D : Mat (Row P) (Col P K)}
    (h : Feasible (glue P K G) D k) {e : Mark P} {c : Col P K} (m : D (.inr e) c) :
    k ≤ K := by
  apply boundFly e (.inl e.val.1) (localCol e c (h.1 _ _ m)) _ (h.2 _ _ m)
  rintro ⟨r,d⟩ f
  obtain ⟨ne,diff,p,q,t⟩ := flySub h.1 f
  refine ⟨?_,localCol e d p⟩
  have a := h.1 _ _ m
  rcases c with c|⟨u,i⟩ <;> rcases d with d|⟨v,j⟩ <;> cases r <;>
    simp [glue] at * <;> grind

theorem privateCol {D : Mat (Row P) (Col P K)}
    (h : Feasible (glue P K G) D k) {e : Mark P} {i : Fin K} {r : R}
    (m : D (.inl r) (.inr (e,i))) : k ≤ K := by
  apply boundFly e (.inr e) (localCol (G:=G) e (.inr (e,i)) rfl) _ (h.2 _ _ m)
  rintro ⟨s,d⟩ f
  obtain ⟨ne,_,_,q,t⟩ := flySub h.1 f
  have a := h.1 _ _ m
  have eq : s = .inr e := by cases s <;> simp [glue] at * <;> grind
  subst s
  exact ⟨rfl,localCol e d t⟩

def restrictOld (D : Mat (Row P) (Col P K)) : Mat R C :=
  fun r c => D (.inl r) (.inl c)

theorem strip {D : Mat (Row P) (Col P K)} (gt : K < k) (h : Feasible (glue P K G) D k) :
    Feasible G (restrictOld D) k ∧
    ∀ a b, D a b → ∃ r c, a = .inl r ∧ b = .inl c ∧ restrictOld D r c := by
  have old : ∀ a b, D a b → ∃ r c, a = .inl r ∧ b = .inl c ∧ restrictOld D r c := by
    rintro (r|e) (c|⟨d,i⟩) p
    · exact ⟨r,c,rfl,rfl,p⟩
    · exact (Nat.not_le.mpr gt (privateCol h p)).elim
    all_goals exact (Nat.not_le.mpr gt (privateRow h p)).elim
  refine ⟨⟨fun _ _ m => h.1 _ _ m,fun r c m => ?_⟩,old⟩
  apply mapMany (fun z w => z = (.inl w.1,.inl w.2)) _ _ (h.2 _ _ m)
  · rintro ⟨u,v⟩ p
    obtain ⟨s,d,l,q,t⟩ := old u v p.2.2.2.2
    subst u v
    exact ⟨(s,d),⟨fun e => p.1 (congrArg Sum.inl e),fun e => p.2.1 (congrArg Sum.inl e),
      p.2.2⟩,rfl⟩
  · exact fun _ _ _ a b => a.trans b.symm

end ButterflyBlock
