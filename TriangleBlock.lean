import BlockTools

/- Glue a clique to each marked pair. The pair itself is never added by glue.
   A missing pair has exactly the same private vertices as a present one. -/
namespace TriangleBlock
open Cone SilentCore BlockTools
variable {V : Type} {k K : Nat} {P G : Dig V}

abbrev Mark (P : Dig V) := {e : V × V // P e.1 e.2 ∧ e.1 ≠ e.2}
abbrev Node (P : Dig V) (K : Nat) := Sum V (Mark P × Fin K)
def side (e : Mark P) (x : V) := x = e.val.1 ∨ x = e.val.2

def glue (P : Dig V) (K : Nat) (G : Dig V) : Dig (Node P K)
  | .inl x, .inl y => G x y
  | .inl x, .inr (e,_) | .inr (e,_), .inl x => side e x
  | .inr (e,i), .inr (d,j) => e = d ∧ i ≠ j

def Sym (G : Dig V) := ∀ x y, G x y → G y x
def Simple (G : Dig V) := ∀ x, ¬ G x x
def Feasible (G D : Dig V) (k : Nat) :=
  (∀ x y, D x y → G x y) ∧ (∀ x y, D x y → tri k D x y)

theorem sym (s : Sym G) : Sym (glue P K G) := by
  rintro (x|⟨e,i⟩) (y|⟨d,j⟩) h
  · exact s _ _ h
  · exact h
  · exact h
  · exact ⟨h.1.symm,Ne.symm h.2⟩

theorem simple (s : Simple G) : Simple (glue P K G) := by
  rintro (x|⟨e,i⟩)
  · exact s x
  · exact fun h => h.2 rfl

theorem sub {H : Dig V} (h : ∀ x y, G x y → H x y) :
    ∀ x y, glue P K G x y → glue P K H x y := by
  rintro (x|⟨e,i⟩) (y|⟨d,j⟩) a
  · exact h x y a
  all_goals exact a

theorem marked {x y : V} (m : P x y) (n : x ≠ y) :
    Many K (fun z => glue P K G (.inl x) z ∧ glue P K G (.inl y) z) := by
  let e : Mark P := ⟨(x,y),m,n⟩
  exact ⟨fun i => .inr (e,i),fun _ => ⟨Or.inl rfl,Or.inr rfl⟩,by simp⟩

theorem protectedSide (s : Sym G) (inc : ∀ x y, P x y → G x y)
    (e : Mark P) (i : Fin K) (x : V) (m : side e x) :
    Many K (fun z => glue P K G (.inr (e,i)) z ∧ glue P K G (.inl x) z) := by
  obtain ⟨y,p,h⟩ : ∃ y, side e y ∧ G x y := by
    rcases m with rfl|rfl
    · exact ⟨_,Or.inr rfl,inc _ _ e.property.1⟩
    · exact ⟨_,Or.inl rfl,s _ _ (inc _ _ e.property.1)⟩
  refine ⟨fun j => if j = i then .inl y else .inr (e,j),?_,?_⟩
  · intro j
    dsimp only; split
    · exact ⟨p,h⟩
    · exact ⟨⟨rfl,Ne.symm (by assumption)⟩,m⟩
  · intro a b; dsimp only; split <;> split <;> simp_all

theorem protectedInner (e : Mark P) (i j : Fin K) (_ne : i ≠ j) :
    Many K (fun z => glue P K G (.inr (e,i)) z ∧ glue P K G (.inr (e,j)) z) := by
  refine ⟨fun l => if l = i then .inl e.val.1 else if l = j then .inl e.val.2
    else .inr (e,l),?_,?_⟩
  · intro l
    dsimp only; split
    · exact ⟨Or.inl rfl,Or.inl rfl⟩
    split
    · exact ⟨Or.inr rfl,Or.inr rfl⟩
    · exact ⟨⟨rfl,Ne.symm (by assumption)⟩,⟨rfl,Ne.symm (by assumption)⟩⟩
  · intro a b
    have n := e.property.2
    dsimp only; split <;> split <;> simp_all <;> grind

theorem extend (ir : Simple G) (le : k ≤ K) (s : Sym G) (inc : ∀ x y, P x y → G x y)
    (old : ∀ x y, G x y → P x y ∨ Many k (fun z => G x z ∧ G y z)) :
    ∀ a b, glue P K G a b → tri k (glue P K G) a b := by
  rintro a b h
  refine ⟨h,?_⟩
  rcases a with x|⟨e,i⟩ <;> rcases b with y|⟨d,j⟩
  · rcases old x y h with m|p
    · exact weaken le (marked m (fun e => ir _ (e ▸ (show G x y from h))))
    · exact push Sum.inl (fun _ _ u => Sum.inl.inj u) (fun _ u => u) p
  · exact weaken le (mono (fun _ u => And.symm u) (protectedSide s inc d j x h))
  · exact weaken le (protectedSide s inc e i y h)
  · obtain ⟨eq,n⟩ := h
    subst d
    exact weaken le (protectedInner e i j n)

theorem low {D : Dig (Node P K)} (simpG : Simple G)
    (h : Feasible (glue P K G) D k) (e : Mark P) (i : Fin K) (x : Node P K)
    (m : glue P K G (.inr (e,i)) x)
    (w : Many k (fun z => D (.inr (e,i)) z ∧ D x z)) : k ≤ K := by
  let a : Node P K := .inr (e,i)
  have loop : Simple (glue P K G) := simple simpG
  have p : Many (k+1) (fun z => z = x ∨ (D a z ∧ D x z)) :=
    addOne x w (fun q => loop x (h.1 _ _ q.2))
  have q := addOne a p (by
    rintro (eq|d)
    · subst x; exact loop a m
    · exact loop a (h.1 _ _ d.1))
  let xs : List (Node P K) := .inl e.val.1 :: .inl e.val.2 ::
    (List.finRange K).map (fun j => .inr (e,j))
  have count := bound (xs:=xs) q (by
    intro z hz
    have u : z = a ∨ glue P K G a z := by
      rcases hz with t|rfl|d
      · exact .inl t
      · exact .inr m
      · exact .inr (h.1 _ _ d.1)
    rcases z with y|⟨d,j⟩
    · have t : side e y := u.resolve_left (by simp [a])
      rcases t with rfl|rfl <;> simp [xs]
    · have eq : e = d := by
        rcases u with t|t
        · simpa [a] using (congrArg Prod.fst (Sum.inr.inj t.symm))
        · exact t.1
      subst d
      have mem : j ∈ List.finRange K := List.mem_iff_getElem.mpr ⟨j.val,by simp,by simp⟩
      simp [xs,mem])
  simp [xs] at count
  omega

def restrictOld (D : Dig (Node P K)) : Dig V := fun x y => D (.inl x) (.inl y)

theorem strip {D : Dig (Node P K)} (ir : Simple G) (s : Sym G)
    (gt : K < k) (h : Feasible (glue P K G) D k) :
    Feasible G (restrictOld D) k ∧
    ∀ a b, D a b → ∃ x y, a = .inl x ∧ b = .inl y ∧ restrictOld D x y := by
  have old : ∀ a b, D a b → ∃ x y, a = .inl x ∧ b = .inl y ∧ restrictOld D x y := by
    rintro (x|⟨e,i⟩) (y|⟨d,j⟩) m
    · exact ⟨x,y,rfl,rfl,m⟩
    · exact (Nat.not_le.mpr gt (low ir h d j _ (sym s _ _ (h.1 _ _ m))
        (mono (fun _ q => q.symm) (h.2 _ _ m).2))).elim
    all_goals exact (Nat.not_le.mpr gt (low ir h e i _ (h.1 _ _ m) (h.2 _ _ m).2)).elim
  refine ⟨⟨fun x y m => h.1 _ _ m,fun x y m => ⟨m,?_⟩⟩,old⟩
  apply mapMany (fun z w => z = Sum.inl w) _ _ (h.2 _ _ m).2
  · rintro z ⟨a,b⟩
    obtain ⟨_,w,_,rfl,_⟩ := old _ _ a
    exact ⟨w,⟨a,b⟩,rfl⟩
  · exact fun _ _ _ a b => a.trans b.symm
end TriangleBlock
