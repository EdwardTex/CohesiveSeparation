import MoonBound
namespace EdgeBudget
open Pivot FivePoint MoonBound
open scoped Classical
variable {V : Type} {A B : Graph V} {D : List V}

-- Deleting a fixed pattern preserves maximality on the remaining compatible vertices.
theorem eraseMany (U : V → Prop) (D W : List V) (nd : W.Nodup)
    (inD : W ⊆ D) (sep : ∀ x ∈ W, ¬U x) (all : ∀ x, U x → x ∈ D) :
    ∃ D' : List V, D'.length = D.length-W.length ∧ ∀ x, U x → x ∈ D' := by
  induction W generalizing D with
  | nil => exact ⟨D,rfl,all⟩
  | cons x xs ih =>
    have k := List.nodup_cons.mp nd
    have w : x ∈ D := inD (by simp)
    have m : xs ⊆ D.erase x := by
      intro z a
      have ne : z ≠ x := fun h => k.1 (h ▸ a)
      exact (List.mem_erase_of_ne ne).mpr (inD (List.mem_cons_of_mem _ a))
    have u : ∀ z, U z → z ∈ D.erase x := by
      intro z a
      have ne : z ≠ x := fun h => sep x (by simp) (h ▸ a)
      exact (List.mem_erase_of_ne ne).mpr (all z a)
    obtain ⟨D',le,v⟩ := ih _ k.2 m (fun z a => sep z (List.mem_cons_of_mem _ a)) u
    rw [List.length_erase_of_mem w] at le
    exact ⟨D',by rw [List.length_cons]; omega,v⟩

theorem pattern (simple : Simple A) (all : ∀ x, x ∈ D)
    {F : Family V} (nd : F.Nodup) (mis : ∀ S ∈ F, MIS A full S)
    (W : List V) (nw : W.Nodup) (fixed : ∀ S ∈ F, ∀ T ∈ F, ∀ x ∈ W, S x ↔ T x) :
    F.length ≤ g (D.length-W.length) := by
  let U := fun z => z ∉ W ∧ ∀ S ∈ F, ∀ w ∈ W, S w → ¬A w z
  let f := fun S : V → Prop => fun z => S z ∧ z ∉ W
  obtain ⟨D',len,m⟩ := eraseMany U D W nw (fun {x} _ => all x)
    (fun x h z => z.1 h) (fun x _ => all x)
  rw [← len]
  apply project nd (restrictCap simple m) f
  · intro S h
    have a := mis S h
    refine ⟨?_,fun x y i j => a.2.1 x y i.1 j.1,?_⟩
    · intro z sz
      refine ⟨sz.2,?_⟩
      intro T t w p b
      exact a.2.1 w z ((fixed T t S h w p).mp b) sz.1
    · intro z k
      rcases a.2.2 z trivial with j|⟨w,p,q⟩
      · exact .inl ⟨j,k.1⟩
      exact .inr ⟨w,⟨p,fun l => k.2 S h w l p (simple.sym _ _ q)⟩,q⟩
  · intro S s T t e
    funext x; apply propext
    by_cases w : x ∈ W
    · exact fixed S s T t x w
    · simpa [f,w] using congrFun e x

def Good (A : Graph V) (x y : V) :=
  ∃ z w, (A x z ∨ A y z) ∧ (A x w ∨ A y w) ∧ z ≠ w

theorem bad (sa : Simple A) (all : ∀ x, x ∈ D) {x y : V} (ne : x ≠ y)
    (no : ¬A x y) (h : ¬Good A x y) {F : Family V} (nd : F.Nodup)
    (mis : ∀ S ∈ F, MIS A full S) :
    F.length ≤ g (D.length-2) ∨ F.length ≤ 2*g (D.length-3) := by
  have pinned (S : V → Prop) (a : MIS A full S) (v : V)
      (atv : v=x ∨ v=y) (u : ¬S v) : ∃ w, S w ∧ (A x w ∨ A y w) := by
    obtain ⟨w,p,q⟩ := (a.2.2 v trivial).resolve_left u
    rcases atv with rfl|rfl
    · exact ⟨w,p,.inl q⟩
    · exact ⟨w,p,.inr q⟩
  by_cases has : ∃ z, A x z ∨ A y z
  · right
    obtain ⟨z,e⟩ := has
    have xz : x ≠ z := by
      rintro rfl
      exact e.elim (sa.loop _) (fun t => no (sa.sym _ _ t))
    have yz : y ≠ z := by
      rintro rfl
      exact e.elim no (sa.loop _)
    have unit (S : V → Prop) (a : MIS A full S) (v : V) (hv : v=x ∨ v=y) :
        S v ↔ ¬(S z ∧ A v z) := by
      constructor
      · exact fun p q => a.2.1 v z p q.1 q.2
      intro b
      apply Classical.byContradiction; intro p
      obtain ⟨w,u,f⟩ := (a.2.2 v trivial).resolve_left p
      have c : A x w ∨ A y w := by rcases hv with rfl|rfl; exact .inl f; exact .inr f
      have r : z = w := Classical.byContradiction fun k => h ⟨z,w,e,c,k⟩
      subst w; exact b ⟨u,f⟩
    have bound (K : Family V) (sub : K.Sublist F) (fix : ∀ S ∈ K, ∀ T ∈ K, S z ↔ T z) :
        K.length ≤ g (D.length-3) := by
      apply pattern sa all (nd.sublist sub) (fun S m => mis S (sub.subset m))
        [x,y,z] (by simp [ne,xz,yz])
      intro S s T t w m
      rcases List.mem_cons.mp m with i|j
      · subst w
        rw [unit S (mis S (sub.subset s)) x (.inl rfl),unit T (mis T (sub.subset t)) x (.inl rfl),fix S s T t]
      rcases List.mem_cons.mp j with i|k
      · subst w
        rw [unit S (mis S (sub.subset s)) y (.inr rfl),unit T (mis T (sub.subset t)) y (.inr rfl),fix S s T t]
      have i := List.mem_singleton.mp k
      subst w; exact fix S s T t
    let p := fun S : V → Prop => decide (S z)
    have a := bound (F.filter p) List.filter_sublist (by
      intro S s T t; simp [p] at s t; simp [s.2,t.2])
    have b := bound (F.filter (fun S => !(p S))) List.filter_sublist (by
      intro S s T t; simp [p] at s t; simp [s.2,t.2])
    rw [partition F p]; omega
  · left
    apply pattern sa all nd mis [x,y] (by simp [ne])
    intro S s T t v hv
    have vv : v=x ∨ v=y := by simpa using hv
    have ok (Z : V → Prop) (m : Z ∈ F) : Z v := by
      apply Classical.byContradiction; intro f
      obtain ⟨w,_,q⟩ := pinned Z (mis _ m) v vv f
      exact has ⟨w,q⟩
    exact ⟨fun _ => ok _ t,fun _ => ok _ s⟩

theorem goodPair (sa : Simple A) (all : ∀ x, x ∈ D) {x y : V} (ne : x ≠ y)
    (no : ¬ A x y) (h : Good A x y) {F : Family V} (nd : F.Nodup)
    (mis : ∀ S ∈ F, MIS A full S ∧ S x ∧ S y) :
    F.length ≤ g (D.length-4) := by
  obtain ⟨z,w,c,d,r⟩ := h
  have nj {v : V} (hv : A x v ∨ A y v) : x ≠ v ∧ y ≠ v := by
    constructor
    · rintro rfl; exact hv.elim (sa.loop _) (fun a => no (sa.sym _ _ a))
    · rintro rfl; exact hv.elim no (sa.loop _)
  have f (S : V → Prop) (m : S ∈ F) (v : V) (hv : A x v ∨ A y v) : ¬S v := by
    obtain ⟨a,b,i⟩ := mis S m
    exact fun p => hv.elim (a.2.1 _ _ b p) (a.2.1 _ _ i p)
  apply pattern sa all nd (fun S m => (mis S m).1) [x,y,z,w]
    (by simp [ne,(nj c).1,(nj c).2,(nj d).1,(nj d).2,r])
  intro S s T t v m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · simp [(mis S s).2.1,(mis T t).2.1]
  · simp [(mis S s).2.2,(mis T t).2.2]
  · simp [f S s _ c,f T t _ c]
  · simp [f S s _ d,f T t _ d]

theorem goodCover (sa : Simple A) (all : ∀ x, x ∈ D) (E : List (V × V))
    (valid : ∀ e ∈ E, e.1 ≠ e.2 ∧ ¬A e.1 e.2 ∧ Good A e.1 e.2)
    (L : Family V) (nd : L.Nodup)
    (ls : ∀ S ∈ L, MIS A full S ∧ ∃ e ∈ E, S e.1 ∧ S e.2) :
    L.length ≤ E.length * g (D.length-4) := by
  induction E generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons s l => have := (ls s (by simp)).2; simp at this
  | cons e es ih =>
    let p := fun S : V → Prop => decide (S e.1 ∧ S e.2)
    obtain ⟨ne,non,q⟩ := valid e (by simp)
    have u : (L.filter p).length ≤ g (D.length-4) := by
      apply goodPair sa all ne non q (nd.sublist List.filter_sublist)
      intro S m
      obtain ⟨a,b⟩ := List.mem_filter.mp m
      exact ⟨(ls S a).1,of_decide_eq_true b⟩
    have v : (L.filter (fun S => !(p S))).length ≤ es.length * g (D.length-4) := by
      apply ih (fun f m => valid f (List.mem_cons_of_mem _ m)) _ (nd.sublist List.filter_sublist)
      intro S m
      obtain ⟨a,b⟩ := List.mem_filter.mp m
      obtain ⟨s,f,mf,h⟩ := ls S a
      refine ⟨s,f,?_,h⟩
      rcases List.mem_cons.mp mf with rfl|m
      · simp [p,h] at b
      exact m
    rw [List.length_cons,Nat.succ_mul,partition L p]
    omega

theorem grow (n : Nat) : g (n+1) ≤ 2*g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => decide
    | k+5 =>
      change 3*g (k+2+1) ≤ 2*(3*g (k+2))
      have := ih (k+2) (by omega); omega

theorem newTwo (sa : Simple A) (all : ∀ x, x ∈ D) (n : 5 ≤ D.length)
    {E : List (V × V)} (u : Updated A B E) (k : E.length ≤ 2)
    {L R : Family V} (d : Diff A B L R) : L.length ≤ 2*g (D.length-3) := by
  by_cases h : ∃ e ∈ E, ¬Good A e.1 e.2
  · obtain ⟨e,m,q⟩ := h
    obtain ⟨ne,no⟩ := u.2.1 e m
    rcases bad sa all ne no q d.left (fun S a => (d.new S a).1) with p|p
    · have w := grow (D.length-3)
      rw [show D.length-3+1 = D.length-2 by omega] at w
      exact Nat.le_trans p w
    · exact p
  · apply Nat.le_trans (goodCover sa all E _ L d.left _) (Nat.mul_le_mul k (up (by omega)))
    · exact fun e m => ⟨(u.2.1 e m).1,(u.2.1 e m).2,
        Classical.byContradiction fun a => h ⟨e,m,a⟩⟩
    · exact fun S s => ⟨(d.new _ s).1,hit u (d.new _ s).1 (d.new _ s).2⟩

-- No external single-graph bound or stability theorem is assumed.
theorem twoEdges (sa : Simple A) (sb : Simple B) (all : ∀ x, x ∈ D) (n : 5 ≤ D.length)
    {E : List (V × V)} (u : Updated A B E) (k : E.length ≤ 2)
    {L R : Family V} (d : Diff A B L R) :
    L.length + R.length ≤ 5*g (D.length-3) := by
  have p := newTwo sa all n u k d
  have q := capFull sb all R d.right (fun S s => (d.gone _ s).1)
  have a := plus (D.length-3) (by omega)
  rw [show D.length-3+3 = D.length by omega] at a
  omega
#print axioms twoEdges
end EdgeBudget
