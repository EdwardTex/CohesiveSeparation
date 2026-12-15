import FaceBranch

/- Rounding by independent binary choices in the physical graph.
   The selected witnesses need not include all cliques. -/
namespace FaceCube
open DeltaFamily Cone BlockTools FaceBranch
variable {V : Type} {P C : Family V} {X S T : SetOf V}
  {u v : V} {a b n : Nat} {D : List V}

def compat (P : Family V) (u v : V) := ∃ F, P F ∧ F u ∧ F v
def used (C : Family V) (u : V) := ∃ W, C W ∧ W u
def moves (C : Family V) (u : V) := used C u ∧ ∃ W, C W ∧ ¬W u
def hit (P C : Family V) := ∀ u v, used C u → used C v → ¬compat P u v →
  ∀ W, C W → W u ∨ W v
def star (C : Family V) (u : V) := fun W => C W ∧ W u
def tops (P : Family V) (X : SetOf V) := fun F => maximal P F ∧ sub X F
def ready (P C : Family V) (X : SetOf V) :=
  P X ∧ ∀ x, X x → ∀ y, moves C y → compat P x y

theorem flip (h : compat P u v) : compat P v u := by
  obtain ⟨F,p,x,y⟩ := h
  exact ⟨_,p,y,x⟩

theorem join {A : Type} {R Q Z : A → Prop} (l : Many a R) (r : Many b Q)
    (dis : ∀ x, R x → Q x → False) (i : ∀ x, R x → Z x)
    (j : ∀ x, Q x → Z x) : Many (a+b) Z := by
  obtain ⟨f,p,e⟩ := l
  obtain ⟨g,q,d⟩ := r
  let w (x : Fin (a+b)) := if h : x.val < a then f ⟨x.val,h⟩ else g ⟨x.val-a,by omega⟩
  refine ⟨w,fun x => ?_,fun x y t => ?_⟩
  · unfold w
    split
    · exact i _ (p _)
    exact j _ (q _)
  · unfold w at t
    split at t <;> split at t
    · have j := congrArg Fin.val (e _ _ t)
      exact Fin.ext j
    · exact (dis _ (p _) (t.symm ▸ q _)).elim
    · exact (dis _ (t.symm ▸ p _) (q _)).elim
    have h := congrArg Fin.val (d _ _ t)
    simp only at h
    omega

theorem clash (cl : ColorLayer.pairwise P) (s : maximal P S)
    (t : maximal P T) (e : S ≠ T) :
    ∃ x y, S x ∧ T y ∧ ¬compat P x y := by
  apply Classical.byContradiction
  intro no
  have p : P (union S T) := by
    apply cl
    rintro x y (i|i) (j|j)
    · exact ⟨_,s.1,i,j⟩
    · exact Classical.byContradiction fun b => no ⟨x,y,i,j,b⟩
    · exact flip (Classical.byContradiction fun b => no ⟨y,x,j,i,b⟩)
    exact ⟨_,t.1,i,j⟩
  exact e (antisym (fun _ a => t.2 _ p (fun _ h => .inr h) _ (.inl a))
    (fun _ a => s.2 _ p (fun _ h => .inl h) _ (.inr a)))

theorem force (cl : ColorLayer.pairwise P) (s : maximal P S)
    (t : used P u) (e : ¬S u) :
    ∃ y, S y ∧ ¬compat P u y := by
  obtain ⟨T,g,h⟩ := t
  apply Classical.byContradiction
  intro no
  have p : P (put S u) := by
    apply cl
    rintro x y (i|rfl) (j|rfl)
    · exact ⟨_,s.1,i,j⟩
    · exact flip (Classical.byContradiction fun b => no ⟨x,i,b⟩)
    · exact Classical.byContradiction fun b => no ⟨y,j,b⟩
    exact ⟨_,g,h,h⟩
  exact e (s.2 _ p (fun _ f => .inl f) _ (.inr rfl))

theorem splitHit (h : hit P C) (c : used C u) (d : used C v)
    (f : ¬compat P u v) (z : Many (2*n+1) C) :
    Many (n+1) (star C u) ∨ Many (n+1) (star C v) := by
  by_cases l : Many (n+1) (star C u)
  · exact .inl l
  right
  apply Classical.byContradiction
  intro no
  obtain ⟨L,a,i⟩ := shortlist l
  obtain ⟨R,b,j⟩ := shortlist no
  have p := bound (xs:=L++R) z (fun x q =>
    List.mem_append.mpr ((h _ _ c d f x q).imp (fun t => i _ ⟨q,t⟩) (fun t => j _ ⟨q,t⟩)))
  rw [List.length_append] at p
  omega

theorem next (cl : ColorLayer.pairwise P) (good : ∀ W, C W → maximal P W)
    (h : hit P C) (a : ready P C X)
    (c : used C u) (d : used C v) (f : ¬compat P u v)
    {w : V} (side : w = u ∨ w = v) :
    ready P (star C w) (put X u) := by
  have r : moves C u := by
    obtain ⟨W,b,i⟩ := d
    exact ⟨c,W,b,fun q => f ⟨_,(good _ b).1,q,i⟩⟩
  constructor
  · obtain ⟨T,t,e⟩ := c
    apply cl
    rintro x y (i|rfl) (j|rfl)
    · exact ⟨_,a.1,i,j⟩
    · exact a.2 _ i _ r
    · exact flip (a.2 _ j _ r)
    exact ⟨_,(good _ t).1,e,e⟩
  · rintro x (i|rfl) y ⟨⟨A,⟨q,k⟩,m⟩,B,⟨b,j⟩,n⟩
    · exact a.2 x i y ⟨⟨A,q,m⟩,B,b,n⟩
    rcases side with rfl|rfl
    · exact ⟨_,(good _ q).1,k,m⟩
    exact Classical.byContradiction fun g => (h _ _ c ⟨A,q,m⟩ g B b).elim
      (fun p => f ⟨_,(good _ b).1,p,j⟩) n

theorem cube (cl : ColorLayer.pairwise P) (her : hereditary P)
    (all : ∀ v, v ∈ D) (good : ∀ W, C W → maximal P W)
    (h : hit P C) (a : ready P C X) (z : Many (2^n+1) C) :
    Many (2^(n+1)) (tops P X) := by
  induction n using Nat.strongRecOn generalizing C X with
  | ind n ih =>
    have i : 2 ≤ 2^n+1 := Nat.succ_le_succ (Nat.pow_pos (by decide : 0 < 2))
    obtain ⟨A,B,p,q,e⟩ := HubTruss.pair (weaken i z)
    obtain ⟨u,v,r,t,f⟩ := clash cl (good _ p) (good _ q) e
    have c : used C u := ⟨A,p,r⟩
    have d : used C v := ⟨B,q,t⟩
    have both : ∀ m, Many m (tops P (put X u)) → Many m (tops P (put X v)) →
        Many (2*m) (tops P X) := by
      intro m l r
      rw [Nat.two_mul]
      exact join l r (fun W o j => f ⟨_,o.1.1,o.2 _ (.inr rfl),j.2 _ (.inr rfl)⟩)
        (fun _ o => ⟨o.1,fun _ x => o.2 _ (.inl x)⟩)
        (fun _ o => ⟨o.1,fun _ x => o.2 _ (.inl x)⟩)
    rw [Nat.pow_succ']
    cases n with
    | zero =>
      exact both 1 (let j := NetDelta.complete her all (next cl good h a c d f (.inl rfl)).1
                    ⟨fun _ => _,fun _ => j,fun x y _ => by omega⟩)
        (let j := NetDelta.complete her all
          (next cl good h a d c (fun b => f (flip b)) (.inl rfl)).1
         ⟨fun _ => _,fun _ => j,fun x y _ => by omega⟩)
    | succ n =>
      rw [Nat.pow_succ'] at z
      have go (w : V) (s : w = u ∨ w = v) (l : Many (2^n+1) (star C w)) :
          Many (2*(2^(n+1))) (tops P X) := by
        have b : hit P (star C w) :=
          fun x y ⟨L,i,k⟩ ⟨M,j,t⟩ g W m => h x y ⟨L,i.1,k⟩ ⟨M,j.1,t⟩ g W m.1
        have g : ∀ T, star C w T → maximal P T := fun T t => good T t.1
        exact both _ (ih n (by omega) g b (next cl good h a c d f s) l)
          (ih n (by omega) g b (next cl good h a d c (fun e => f (flip e)) s.symm) l)
      exact (splitHit h c d f z).elim (go u (.inl rfl)) (go v (.inr rfl))
end FaceCube
