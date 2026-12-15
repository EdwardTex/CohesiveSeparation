import LossSAT
import TwoBirthHost

namespace FrozenLoss
open SilentCore TriangleBlock BlockTools Cone
variable {V : Type} {P G : Dig V} {K k : Nat}

/- Attaching a private clique to each old edge protects all old labels.
   New edges among original vertices cannot raise the uniform ceiling. -/
theorem cap (L : List V) (all : ∀ x, x ∈ L) (le : L.length ≤ K+1)
    (x : TriangleBlock.Node P K) (h : coreAt (glue P K G) k x) : k ≤ K+1 := by
  obtain ⟨S,m,s⟩ := h
  apply Nat.le_of_not_gt
  intro gt
  have no : ∀ e i, ¬S (.inr (e,i)) := by
    intro e i p
    let xs : List (TriangleBlock.Node P K) := .inl e.val.1 :: .inl e.val.2 ::
      (List.finRange K).map (fun j => .inr (e,j))
    have w := addOne (Sum.inr (e,i) : TriangleBlock.Node P K) (s (.inr (e,i)) p).2 (fun u => u.2.2 rfl)
    have b := bound (xs:=xs) w (by
      rintro (y|⟨d,j⟩) q
      · have v : side e y := (q.resolve_left (by simp)).2
        rcases v with rfl|rfl <;> simp [xs]
      · have eq : d = e := by
          rcases q with a|a
          · exact congrArg Prod.fst (Sum.inr.inj a)
          · exact a.2.1.symm
        subst d
        have mem : j ∈ List.finRange K := List.mem_iff_getElem.mpr ⟨j.val,by simp,by simp⟩
        simp [xs,mem])
    simp [xs] at b
    omega
  have b := bound (xs:=L.map Sum.inl) (s _ m).2 (by
    rintro (v|⟨e,i⟩) t
    · exact List.mem_map.mpr ⟨v,all v,rfl⟩
    · exact (no e i t.1).elim)
  simp at b
  omega

theorem flat (L : List V) (all : ∀ x, x ∈ L) (le : L.length ≤ K+1)
    (sp : Sym P) (ip : Simple P) (neigh : ∀ x, ∃ y, P x y)
    (sg : Sym G) (ig : Simple G) (inc : ∀ x y, P x y → G x y) :
    (∀ x k, coreAt (glue P K G) k x ↔ k ≤ K+1) ∧
    (∀ x y, glue P K P x y → ∀ k, edgeAt (glue P K G) k x y ↔ k ≤ K) := by
  have high : ∀ x y, glue P K P x y → edgeAt (glue P K G) K x y := by
    intro x y m
    exact ⟨glue P K P,m,TriangleBlock.sub inc,
      TriangleBlock.extend ip (Nat.le_refl _) sp (fun _ _ p => p) (fun _ _ p => .inl p)⟩
  constructor
  · intro x k
    refine ⟨cap L all le x,fun h => ?_⟩
    obtain ⟨y,a⟩ : ∃ y, glue P K P x y := by
      rcases x with v|⟨e,i⟩
      · obtain ⟨w,m⟩ := neigh v
        exact ⟨.inl w,m⟩
      · exact ⟨.inl e.val.1,Or.inl rfl⟩
    obtain ⟨S,p,q⟩ := TwoBirthHost.trussCore (sym sg) (simple ig) (high _ _ a)
    exact ⟨S,p,fun _ m => ⟨m,weaken h (q _ m).2⟩⟩
  · intro x y m k
    constructor
    · exact fun a => Nat.le_of_succ_le_succ
        (cap L all le _ (TwoBirthHost.trussCore (sym sg) (simple ig) a))
    · intro h
      obtain ⟨D,t,a,b⟩ := high _ _ m
      exact ⟨D,t,a,fun _ _ u => ⟨u,weaken h (b _ _ u).2⟩⟩
end FrozenLoss

namespace LossSAT
open DeltaFamily SilentCore TriangleBlock Point
variable {I C : Type} {F : Formula I C} {K : Nat}

def graphOf (F : Formula I C) (new : Prop) : Dig (Point I C) :=
  fun a b => a ≠ b ∧ ok F a b ∧ (new ∨ ¬(a = x ∧ b = y) ∧ ¬(a = y ∧ b = x))

theorem graphSym (F : Formula I C) (p : Prop) : Sym (graphOf F p) := by
  rintro a b ⟨n,g,u⟩
  exact ⟨Ne.symm n,sym _ _ _ g,by grind⟩

theorem graphSub (F : Formula I C) (p : Prop) :
    ∀ a b, graphOf F False a b → graphOf F p a b :=
  fun _ _ t => ⟨t.1,t.2.1,.inr (t.2.2.resolve_left id)⟩

theorem neighbor (F : Formula I C) (i : I) : ∀ a, ∃ b, graphOf F False a b := by
  rintro (_|_|_|⟨j,b⟩|c)
  · exact ⟨lit i true,by simp [graphOf,ok]⟩
  · exact ⟨shield,by simp [graphOf,ok]⟩
  · exact ⟨y,by simp [graphOf,ok]⟩
  · exact ⟨x,by simp [graphOf,ok]⟩
  · exact ⟨x,by simp [graphOf,ok]⟩

abbrev Host (F : Formula I C) (K : Nat) := Node (graphOf F False) K
abbrev net (F : Formula I C) (K : Nat) (p : Prop) :=
  glue (graphOf F False) K (graphOf F p)
def embed (F : Formula I C) (K : Nat) (S : SetOf (Point I C)) : SetOf (Host F K)
  | .inl a => S a
  | .inr _ => False

theorem profiles (i : I) (L : List (Point I C)) (all : ∀ a, a ∈ L) (le : L.length ≤ K+1)
    (F : Formula I C) (p : Prop) :
    (∀ z k, Cone.coreAt (net F K p) k z ↔ k ≤ K+1) ∧
    (∀ a b, net F K False a b → ∀ k, Cone.edgeAt (net F K p) k a b ↔ k ≤ K) :=
  FrozenLoss.flat L all le (graphSym F False) (fun _ h => h.1 rfl) (neighbor _ i)
    (graphSym _ _) (fun _ h => h.1 rfl) (graphSub F p)

abbrev clique (G : Dig V) : Family V := fun S =>
  ∀ a, S a → ∀ b, S b → a ≠ b → G a b

theorem cliqueHer (G : Dig V) : hereditary (clique G) :=
  fun _ _ h p a u b v => p a (h a u) b (h b v)

theorem oneEdit (F : Formula I C) (K : Nat) :
    Online.Adds (net F K False) (net F K True) (.inl x) (.inl y) := by
  refine ⟨by simp [net,glue,graphOf],?_⟩
  rintro (a|⟨e,i⟩) (b|⟨d,j⟩) <;> simp [net,glue,graphOf]
  by_cases h : a = x ∧ b = y
  · rcases h with ⟨rfl,rfl⟩; simp [ok]
  by_cases t : a = y ∧ b = x
  · rcases t with ⟨rfl,rfl⟩; simp [ok]
  grind

theorem relax (F : Formula I C) (K : Nat) :
    clique (net F K False) = old (clique (net F K True)) (embed F K ends) := by
  funext S
  apply propext
  have h := oneEdit F K
  constructor
  · intro a
    exact ⟨fun z m w n t => (h.2 _ _).mpr (.inl (a z m w n t)),
      fun e => h.1 (a _ (e (.inl x) (.inl rfl)) _ (e (.inl y) (.inr rfl)) (by simp))⟩
  · rintro ⟨a,n⟩ z m w q t
    refine ((h.2 _ _).mp (a z m w q t)).resolve_right ?_
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> apply n <;>
      rintro (u|v) p <;> simp [embed,ends] at p <;> rcases p with rfl|rfl <;> assumption

theorem restrict {S : SetOf (Host F K)} (h : clique (net F K True) S) :
    valid F (fun a => S (.inl a)) := by
  intro a m b n
  by_cases e : a = b
  · subst b; exact loop _ _
  · exact (show graphOf F True a b from
      h (.inl a) m (.inl b) n (fun t => e (Sum.inl.inj t))).2.1

theorem embedded {A : SetOf (Point I C)} (p : valid F A) :
    clique (net F K True) (embed F K A) := by
  rintro (a|u) m (b|v) n d
  · exact ⟨fun t => d (congrArg Sum.inl t),p a m b n,.inl trivial⟩
  all_goals first | exact False.elim m | exact False.elim n

theorem endsIff {A : SetOf (Point I C)} :
    sub (embed F K ends) (embed F K A) ↔ sub ends A := by
  constructor
  · exact fun h a => h (.inl a)
  · rintro h (a|v) m
    · exact h a m
    · exact False.elim m

theorem staysBase {S : SetOf (Host F K)} (p : clique (net F K True) S)
    (m : sub (embed F K ends) S) :
    S = embed F K (fun a => S (.inl a)) := by
  funext z
  rcases z with a|⟨e,i⟩
  · rfl
  · apply propext
    refine ⟨fun t => ?_,fun t => False.elim t⟩
    have a : side e x := p (.inl x) (m (.inl x) (.inl rfl)) _ t (by simp)
    have b : side e y := p (.inl y) (m (.inl y) (.inr rfl)) _ t (by simp)
    have g := e.property.1.2.2
    simp [graphOf,side] at a b g
    rcases a with a|a <;> rcases b with b|b <;> simp_all <;> cases (a.trans b.symm)

theorem physicalBirth {S : SetOf (Host F K)} :
    birth (clique (net F K True)) (embed F K ends) S ↔ ∃ f, S = embed F K (sheet f) := by
  rw [birthIff]
  constructor
  · rintro ⟨m,e⟩
    obtain ⟨f,s⟩ := covers (restrict m.1) (fun z => e (.inl z))
    have inc : sub S (embed F K (sheet f)) := by
      intro z t
      have w := t
      rw [staysBase m.1 e] at w
      rcases z with a|v
      · exact s a t
      · exact False.elim w
    exact ⟨f,antisym inc (m.2 _ (embedded (feasible _ _)) inc)⟩
  · rintro ⟨f,rfl⟩
    refine ⟨⟨embedded (feasible _ _),?_⟩,endsIff.mpr (endpoints f)⟩
    intro T p t
    have base := staysBase p (comp (endsIff.mpr (endpoints f)) t)
    have a := (births (F:=F) (S:=sheet f)).mpr ⟨f,rfl⟩
    have b := a.1.2 _ (restrict p) (fun z => t (.inl z))
    rintro (z|v) m
    · exact b z m
    · rw [base] at m
      exact False.elim m

theorem dropEmbed (F : Formula I C) (K : Nat) (A : SetOf (Point I C)) (z : Point I C) :
    drop (embed F K A) (.inl z) = embed F K (drop A z) := by
  funext a; cases a <;> simp [drop,embed]

theorem survives {A : SetOf (Point I C)} (three : Three A) :
    maximal (old (clique (net F K True)) (embed F K ends)) (embed F K A) ↔
      maximal (old (valid F) ends) A := by
  constructor
  · rintro ⟨⟨p,n⟩,m⟩
    refine ⟨⟨restrict p,fun h => n (endsIff.mpr h)⟩,?_⟩
    intro B q t
    have inc : sub (embed F K A) (embed F K B) := by
      rintro (a|v) u
      · exact t _ u
      · exact False.elim u
    exact fun z => m _ ⟨embedded q.1,fun h => q.2 (endsIff.mp h)⟩ inc (.inl z)
  · rintro ⟨⟨p,n⟩,m⟩
    refine ⟨⟨embedded p,fun h => n (endsIff.mp h)⟩,?_⟩
    intro T q t
    rintro (a|⟨e,i⟩) u
    · apply m (fun z => T (.inl z)) _ (fun z => t (.inl z)) a u
      refine ⟨restrict q.1,fun h => q.2 ?_⟩
      rintro (b|v) w
      · exact h _ w
      · exact False.elim w
    · have two : ∀ z, A z → side e z :=
        fun z w => q.1 (.inl z) (t _ w) _ u (by simp)
      obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := three
      have pa := two _ ha
      have pb := two _ hb
      have pc := two _ hc
      unfold side at pa pb pc
      rcases pa with pa|pa <;> rcases pb with pb|pb <;> rcases pc with pc|pc <;> simp_all

theorem physicalLoss (i j : I) (ne : i ≠ j) (S : SetOf (Host F K)) :
    (maximal (clique (net F K False)) S ∧ ¬maximal (clique (net F K True)) S) ↔
    ∃ f, Sat F f ∧ S = embed F K (drop (sheet f) y) := by
  have three : ∀ f : I → Bool, ∀ a : Point I C, ends a → Three (drop (sheet f) a) := by
    rintro f a (rfl|rfl)
    · exact ⟨y,lit i (f i),lit j (f j),by simp [drop,sheet,ne]⟩
    · exact ⟨x,lit i (f i),lit j (f j),by simp [drop,sheet,ne]⟩
  rw [relax]
  change loss _ _ _ ↔ _
  rw [lossIff (cliqueHer _)]
  constructor
  · rintro ⟨m,T,z,b,t,rfl⟩
    obtain ⟨f,rfl⟩ := physicalBirth.mp b
    rcases z with a|v
    · rw [dropEmbed] at m ⊢
      have p := (survives (three f a t)).mp m
      rcases (show ends a from t) with rfl|rfl
      · exact (ySide _ _ p).elim
      · exact ⟨f,xSide.mp p,rfl⟩
    · exact False.elim t
  · rintro ⟨f,p,rfl⟩
    exact ⟨(survives (three f y (.inr rfl))).mpr (xSide.mpr p),_,.inl y,
      physicalBirth.mpr ⟨f,rfl⟩,.inr rfl,(dropEmbed _ _ _ _).symm⟩
end LossSAT
