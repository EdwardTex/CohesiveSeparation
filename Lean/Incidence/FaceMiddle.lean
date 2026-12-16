import FaceDirectedRate

namespace FaceMiddle
open DeltaFamily FaceCount FaceProduct Cone FaceDouble FaceMass FaceReturns
open FaceCube (used)
open FaceAnchor (tour)
open FaceSides (pair inside twins)
open Mass (num)
open scoped Classical
variable {V : Type} {D : List V} {Ω : List (SetOf V)} {C : Family V}
  {G : V → V → Prop} {W : SetOf V} {x y z a b c : V} {k : Nat}

def edge (C : Family V) (x y : V) := x ≠ y ∧ ∃ W, C W ∧ W x ∧ W y
def third (C : Family V) (x y z : V) :=
  z ≠ x ∧ z ≠ y ∧ ∃ W, C W ∧ W x ∧ W y ∧ W z

theorem swap (j : third C x y z) : third C y x z := by
  obtain ⟨l,r,W,p,u,v,t⟩ := j
  exact ⟨r,l,W,p,v,u,t⟩

theorem join (j : third C x y z) : edge C x z := by
  obtain ⟨l,_,W,p,u,_,t⟩ := j
  exact ⟨Ne.symm l,W,p,u,t⟩

theorem dir (s : Site D Ω C G 3 k) (j : edge C x y) : G x y ∨ G y x := by
  obtain ⟨l,W,p,u,v⟩ := j
  exact (s.ok _ p).1.1 _ _ u v l

theorem realize (s : Site D Ω C G 3 k) (l : x ≠ y) (j : third C x y z) :
    maximal (tour G) (put (pair x y) z) := by
  obtain ⟨v,t,W,p,a,b,c⟩ := j
  have e : put (pair x y) z = W := by
    apply FaceBranch.same s.g
    · intro u i
      rcases i with i|rfl
      · rcases inside.mp i with rfl|rfl <;> assumption
      exact c
    rw [plus s.g _ (fun q => (inside.mp q).elim v t),twins s.g l,s.len _ p]
  rw [e]; exact s.ok W p

theorem counts (s : Site D Ω C G 3 k) (j : edge C x y) :
    num D (third C x y) = num Ω (rows C (pair x y)) ∧
    k ≤ num D (third C x y) := by
  have form (T) (t : rows C (pair x y) T) :
      ∃ z, third C x y z ∧ put (pair x y) z=T := by
    obtain ⟨z,v,w⟩ := gap (D:=D) (A:=pair x y) (B:=T) (by rw [twins s.g j.1,s.len _ t.1]; decide)
    have a := t.2 _ (inside.mpr (.inl rfl))
    have b := t.2 _ (inside.mpr (.inr rfl))
    refine ⟨z,⟨fun e => w (inside.mpr (.inl e)),fun e => w (inside.mpr (.inr e)),_,t.1,a,b,v⟩,?_⟩
    exact FaceBranch.same s.g (fun _ i => i.elim (t.2 _) (fun e => e.symm ▸ v))
      (by rw [plus s.g _ w,twins s.g j.1,s.len _ t.1])
  have eq : num D (third C x y) = num Ω (rows C (pair x y)) := by
    apply Nat.le_antisymm
    · apply (many s.o).mp
      apply mapMany (fun z T => third C x y z ∧ put (pair x y) z=T) _ _ (enumerate s.g _)
      · rintro z h
        obtain ⟨T,p,u,v,r⟩ := h.2.2
        have t : rows C (pair x y) T :=
          ⟨p,fun _ b => (inside.mp b).elim (fun e => e.symm ▸ u) (fun e => e.symm ▸ v)⟩
        obtain ⟨a,_,e⟩ := form T t
        have f : z=a := (e.symm ▸ r : put (pair x y) a z).resolve_left
          (fun l => (inside.mp l).elim h.1 h.2.1)
        exact ⟨T,t,h,f.symm ▸ e⟩
      rintro a b T ⟨u,rfl⟩ ⟨_,v⟩
      have m : put (pair x y) b a := by rw [v]; exact .inr rfl
      exact m.resolve_left (fun l => (inside.mp l).elim u.1 u.2.1)
    apply (many s.g).mp
    apply mapMany (fun T z => put (pair x y) z=T) form _ (enumerate s.o _)
    exact fun _ _ _ i j => i.symm.trans j
  refine ⟨eq,?_⟩
  obtain ⟨_,T,p,u,v⟩ := j
  obtain ⟨z,t,e⟩ := form T ⟨p,fun _ b =>
    (inside.mp b).elim (fun f => f.symm ▸ u) (fun f => f.symm ▸ v)⟩
  have l : drop T z=pair x y := by
    rw [←e]; exact antisym (fun _ q => q.1.resolve_right q.2)
      (fun _ q => ⟨.inl q,by rintro rfl; exact (inside.mp q).elim t.1 t.2.1⟩)
  rw [eq,←l]
  exact s.sup T p z (by rw [←e]; exact .inr rfl)

/-- An arc between two alternatives forces a cycle through a point of their ridge. -/
theorem conflict (s : Site D Ω C G 3 k) (l : x ≠ y)
    (i : third C x y a) (j : third C x y b) (u : G a b) :
    (G b x ∧ G x a) ∨ (G b y ∧ G y a) := by
  obtain ⟨w,h,t,r⟩ := FaceSlot.pivot s.asym (realize s l i).1 (realize s l j).1 u
    (fun p => (inside.mp p).elim i.1 i.2.1) (fun p => (inside.mp p).elim j.1 j.2.1) (by
      intro v
      have m := (realize s l i).2 _ v (fun _ q => .inl q) b (.inr rfl)
      have e := m.resolve_left (fun p => (inside.mp p).elim j.1 j.2.1)
      subst b; exact s.asym _ _ u u)
  rcases inside.mp h with rfl|rfl
  · exact .inl ⟨t,r⟩
  exact .inr ⟨t,r⟩

theorem ne (s : Site D Ω C G 3 k) (t : G x y) : x ≠ y := by
  rintro rfl; exact s.asym _ _ t t

theorem chain (s : Site D Ω C G 3 k) (i : third C x y z) (p : G x y) (q : G y z) : G x z := by
  obtain ⟨W,t,a,b,c⟩ := i.2.2
  exact (s.ok _ t).1.2 _ _ _ a b c p q

theorem middle (s : Site D Ω C G 3 k) (i : third C x y z) (p : G x y) (q : G y z) :
    num D (third C x y) + num D (third C y z) ≤ num D (edge C y) := by
  apply Mass.disj D _ (fun _ _ j => join (swap j)) (fun _ _ => join)
  intro t _ l r
  obtain ⟨U,j,u,v,w⟩ := r.2.2
  obtain ⟨T,m,f,g,h⟩ := l.2.2
  have e := (s.ok _ j).1.2
  have d := (s.ok _ m).1.2
  rcases dir s (join (swap r)) with a|a
  · have y' := e _ _ _ u v w q a
    rcases conflict s (ne s p) i l a with b|b
    · exact s.asym _ _ p (d _ _ _ g h f y' b.1)
    exact s.asym _ _ y' b.1
  rcases conflict s (ne s p) l i a with b|b
  · exact s.asym _ _ (chain s i p q) b.1
  exact s.asym _ _ q b.1

theorem sizes (s : Site D Ω C G 3 k) (l : x ≠ y) (i : third C x y z) :
    k ≤ num D (third C x y) := by
  obtain ⟨W,p,u,v,_⟩ := i.2.2
  exact (counts s ⟨l,W,p,u,v⟩).2

theorem spread (s : Site D Ω C G 3 k) (i : third C x y z) (p : G x y) (q : G y z) :
    2*k+1 ≤ num D (used C) ∧
    (num D (used C) ≤ 2*k+1 →
      num D (third C x y)=k ∧ num D (third C y z)=k ∧ ∀ t, used C t → t ≠ y → edge C y t) := by
  have j := middle s i p q
  have l := sizes s (ne s p) i
  have r := (counts s (join (swap i))).2
  have g : sub (edge C y) (drop (used C) y) := by
    rintro t ⟨h,W,w,_,a⟩; exact ⟨⟨W,w,a⟩,Ne.symm h⟩
  obtain ⟨W,w,_,a,_⟩ := i.2.2
  have h := FaceRows.minus s.g (show used C y from ⟨W,w,a⟩)
  have d := Mass.mono D (fun t _ => g t)
  refine ⟨by omega,fun b => ⟨by omega,by omega,?_⟩⟩
  intro t u v
  apply Classical.byContradiction
  intro f
  have := Mass.strict (s.g.all t) (show drop (used C) y t from ⟨u,v⟩) f (fun _ _ => g _)
  omega

theorem rotate (l : x ≠ y) (j : third C x y z) : third C y z x := by
  obtain ⟨h,_,W,p,t,u,v⟩ := j
  exact ⟨l,Ne.symm h,W,p,u,v,t⟩

theorem choose (s : Site D Ω C G 3 k) (j : edge C x y) (p : 0 < k) :
    ∃ z, third C x y z := by
  obtain ⟨z,i,_⟩ := gap (D:=D) (A:=FaceBlocks.nil V) (B:=third C x y)
    (by rw [FaceBlocks.zero]; exact Nat.lt_of_lt_of_le p (counts s j).2)
  exact ⟨z,i⟩

theorem sorted (s : Site D Ω C G 3 k) (p : G x y) (i : third C x y z) :
    (G z x ∧ third C z x y) ∨ (G x z ∧ G z y) ∨ (G y z) := by
  rcases dir s (join i) with t|t
  · rcases dir s (join (swap i)) with a|a
    · exact .inr (.inr a)
    exact .inr (.inl ⟨t,a⟩)
  exact .inl ⟨t,swap (rotate (Ne.symm (ne s p)) (swap i))⟩

theorem orientation (s : Site D Ω C G 3 k) (j : edge C x y) (p : G x y) (hk : 2 ≤ k) :
    2*k+1 ≤ num D (used C) ∧ (num D (used C) ≤ 2*k+1 → num D (third C x y)=k) := by
  obtain ⟨z,i⟩ := choose s j (by omega)
  rcases sorted s p i with ⟨t,r⟩|⟨t,r⟩|t
  · have a := spread s r t p
    exact ⟨a.1,fun l => (a.2 l).2.1⟩
  · have a := spread s (rotate j.1.symm (swap i)) t r
    refine ⟨a.1,fun l => ?_⟩
    obtain ⟨u,v,d,e,f⟩ := HubTruss.pair ((many s.g).mpr (Nat.le_trans hk (counts s j).2))
    obtain ⟨w,h,n⟩ : ∃ w, third C x y w ∧ w ≠ z :=
      if g : u=z then ⟨v,e,g ▸ Ne.symm f⟩ else ⟨u,d,g⟩
    rcases sorted s p h with ⟨b,c⟩|⟨b,c⟩|b
    · exact ((spread s c b p).2 l).2.1
    · obtain ⟨T,m,_,_,o'⟩ := h.2.2
      rcases dir s ((a.2 l).2.2 w ⟨T,m,o'⟩ n) with v'|v'
      · rcases conflict s j.1 i h v' with u|u
        · exact (s.asym _ _ b u.1).elim
        exact (s.asym _ _ r u.2).elim
      rcases conflict s j.1 h i v' with u|u
      · exact (s.asym _ _ t u.1).elim
      exact (s.asym _ _ c u.2).elim
    exact ((spread s h p b).2 l).1
  have a := spread s i p t
  exact ⟨a.1,fun l => (a.2 l).1⟩

theorem regular (s : Site D Ω C G 3 k) (j : edge C x y) (hk : 2 ≤ k) :
    2*k+1 ≤ num D (used C) ∧ (num D (used C) ≤ 2*k+1 → num D (third C x y)=k) := by
  rcases dir s j with p|p
  · exact orientation s j p hk
  obtain ⟨n,W,w,t,u⟩ := j
  have a := orientation s ⟨n.symm,W,w,u,t⟩ p hk
  have e : third C x y=third C y x := antisym (fun _ => swap) (fun _ => swap)
  rw [e]; exact a
end FaceMiddle
