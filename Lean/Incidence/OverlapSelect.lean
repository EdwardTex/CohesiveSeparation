import OverlapTree

/- Construct the counting tree. A batch of far residual tests either
   succeeds or exhausts the options, revealing a bounded set of bits
   on which to branch. All leaf counts are for actual lists. -/
namespace OverlapSelect
open DeltaFamily RankJoin EditPacking OverlapRepair OverlapTree
open Classical
noncomputable section
variable {V : Type} {H R : Family V} {F M : List (SetOf V)}
  {W S Z D : List V} {K a b k w t d : Nat}

def agree (S : List V) (X Y : SetOf V) := ∀ v ∈ S, X v ↔ Y v
def fixed (M : List (SetOf V)) (S : List V) :=
  ∀ X ∈ M, ∀ Y ∈ M, agree S X Y
def closed (H : Family V) (F : List (SetOf V)) (S : List V) :=
  F.Nodup ∧ (∀ X ∈ F, maximal (avoids H) X) ∧
  ∀ X ∈ F, ∀ Y, maximal (avoids H) Y → agree S X Y → Y ∈ F

/-- Radius-two lists are allowed to contain repeated elements.
    The repair applies only to independent residuals of size at most a. -/
structure locality (H : Family V) (a b K : Nat) : Prop where
  guard : ∀ S : List V, ∃ Z : List V, Z.length ≤ S.length * b ∧
    ∀ A : SetOf V, (∀ v, A v → v ∉ Z) →
    ∀ v ∈ S, ¬ring H (ring H A) v
  forceable : ∀ A : SetOf V, ∀ L : List V, L.length ≤ a → sub A (pts L) →
    ∃ B : List V, 2^B.length ≤ K+1 ∧ sub (ring H (ring H A)) (pts B)

theorem conditionOn (c : closed H F W) (p : SetOf V → Prop)
    (u : ∀ X Y, agree S X Y → (p X ↔ p Y)) :
    closed H (pick F p) (W ++ S) := by
  refine ⟨distinct c.1,fun X h => c.2.1 X (picked.mp h).1,?_⟩
  intro X h Y g z
  obtain ⟨i,j⟩ := picked.mp h
  exact picked.mpr ⟨c.2.2 X i Y g (fun v hv => z v (by simp [hv])),
    (u X Y (fun v hv => z v (by simp [hv]))).mp j⟩

def compatible (H R : Family V) (M : List (SetOf V)) (W : List V) :=
  ∀ X ∈ M, ∀ E, R E → live (pts W) X E → avoids H E

theorem trials (loc : locality H a b K) (all : ∀ v, v ∈ D)
    (valid : compatible H R M W)
    (g : fixed M W) (targets : ∀ X ∈ M, avoids R X)
    (n : ∀ X ∈ M, width R (pts W) X (k+1)) (ka : k+1 ≤ a)
    (c : closed H F W) (mnd : M.Nodup) (m : M ⊆ F) (t : Nat) :
    (∃ f, reductions K t F.length f ∧ M.length ≤ f) ∨
    ∃ Z : List V, Z.length ≤ (W.length + t*a)*b ∧
      ∀ X ∈ M, width R (pts (W ++ Z)) X k := by
  suffices aux : ∀ j, j ≤ t → (∃ (S : List V) (G : List (SetOf V)), S.length ≤ W.length + j*a ∧
      closed H G S ∧ M ⊆ G ∧ reductions K j F.length G.length) ∨
      ∃ Z : List V, Z.length ≤ (W.length + t*a)*b ∧
        ∀ X ∈ M, width R (pts (W ++ Z)) X k by
    rcases aux t (Nat.le_refl _) with ⟨S,G,_,_,u,z⟩|h
    · exact .inl ⟨_,z,NetRoute.fit mnd u⟩
    exact .inr h
  intro j
  induction j with
  | zero => exact fun _ => .inl ⟨W,F,by simp,c,m,.start _⟩
  | succ j ih =>
    intro jt
    rcases ih (by omega) with ⟨S,G,s,u,v,z⟩|h
    case inr => exact .inr h
    obtain ⟨Z,bz,f⟩ := loc.guard S
    by_cases p : ∃ X ∈ M, ∃ E, R E ∧ live (pts W) X E ∧
        ∀ v, E v → ¬pts W v → v ∉ Z
    case neg =>
      refine .inr ⟨Z,Nat.le_trans bz (Nat.mul_le_mul_right _
        (Nat.le_trans s (Nat.add_le_add_left (Nat.mul_le_mul_right a (by omega : j ≤ t)) _))),?_⟩
      intro X hx
      have hit : ∀ E, R E → live (pts W) X E → ∃ v, E v ∧ ¬pts W v ∧ pts Z v := by
        intro E e l
        exact Classical.byContradiction fun y =>
          p ⟨X,hx,E,e,l,fun i hi hwi hzi => y ⟨i,hi,hwi,hzi⟩⟩
      have eq : pts (W ++ Z) = union (pts W) (pts Z) := by
        funext i
        simp [pts,union]
      rw [eq]
      exact decrease (n X hx) hit
    obtain ⟨X,hx,E,e,l,far⟩ := p
    obtain ⟨P,hp,h⟩ := n X hx E e l
    let A : SetOf V := fun i => E i ∧ ¬pts W i
    have indep : avoids H A :=
      downward H _ _ (fun _ y => y.1) (valid X hx E e l)
    obtain ⟨B,cap,locB⟩ := loc.forceable A P (Nat.le_trans hp ka)
      (fun _ i => h _ i.1 i.2)
    let test := fun Y => ¬sub A Y
    have piece : ∀ Y T, agree P Y T → (test Y ↔ test T) := by
      intro Y T q
      exact not_congr ⟨fun y i hi => (q i (h i hi.1 hi.2)).mp (y i hi),
        fun y i hi => (q i (h i hi.1 hi.2)).mpr (y i hi)⟩
    refine .inl ⟨S ++ P,pick G test,?_,conditionOn u test piece,?_,.step z ?_⟩
    · rw [List.length_append,Nat.succ_mul]
      omega
    · intro Y hy
      refine picked.mpr ⟨v hy,fun q => targets Y hy E e ?_⟩
      intro i hi
      by_cases y : pts W i
      · exact (g X hx Y hy i y).mp (l i hi y)
      exact q i ⟨hi,y⟩
    apply avoidsBound G u.1 _ cap
    intro Y hy
    obtain ⟨T,maxT,r,o⟩ := repair all (u.2.1 Y hy) indep
    have q : agree S Y T := fun i hi => o i (f A (fun v hv => far v hv.1 hv.2) i hi)
    exact ⟨T,u.2.2 Y hy T maxT q,r,fun i hi => o i (fun d => hi (locB i d))⟩

theorem pad (h : tree K t d w k) : tree K t (d+1) w k := by
  induction h with
  | thin r b => exact .thin r b
  | one b => exact .one b
  | fork _ _ i j => exact .fork i j

theorem mergeBits {prop : Nat → Nat → Nat → Prop}
    (fork : ∀ {d n m u v}, prop d n m → prop d u v → prop (d+1) (n+u) (m+v))
    (c : closed H F W) (mnd : M.Nodup) (m : M ⊆ F)
    (g : fixed M W) (Z : List V)
    (next : ∀ (G N : List (SetOf V)), closed H G (W ++ Z) → N.Nodup →
       N ⊆ G → N ⊆ M → fixed N (W ++ Z) → prop d G.length N.length) :
    prop (d + Z.length) F.length M.length := by
  induction Z generalizing W F M with
  | nil => exact next F M (by simpa) mnd m (List.Subset.refl _) (by simpa)
  | cons i Z ih =>
    have side (p : SetOf V → Prop) (a : ∀ X Y, agree [i] X Y → (p X ↔ p Y))
        (u : ∀ X Y, p X → p Y → (X i ↔ Y i)) :
        prop (d + Z.length) (pick F p).length (pick M p).length := by
      refine ih (conditionOn c p a) (distinct mnd)
        (fun {_} h => picked.mpr ⟨m (picked.mp h).1,(picked.mp h).2⟩) ?_ ?_
      · intro X x Y y j hj
        obtain ⟨sx,px⟩ := picked.mp x
        obtain ⟨sy,py⟩ := picked.mp y
        simp only [List.mem_append,List.mem_singleton] at hj
        exact hj.elim (g X sx Y sy j) (fun e => e.symm ▸ u X Y px py)
      intro G N k l v b f
      rw [List.append_assoc,List.singleton_append] at k f
      exact next G N k l v (fun {_} h => (picked.mp (b h)).1) f
    have x := side (fun X => X i) (fun _ _ z => z i (by simp))
      (fun _ _ a b => ⟨fun _ => b,fun _ => a⟩)
    have y := side (fun X => ¬X i) (fun _ _ z => not_congr (z i (by simp)))
      (fun _ _ a b => ⟨fun h => (a h).elim,fun h => (b h).elim⟩)
    rw [EditPacking.split F (fun X => X i),EditPacking.split M (fun X => X i),
      List.length_cons,← Nat.add_assoc]
    exact fork x y

theorem reveal (c : closed H F W) (mnd : M.Nodup) (m : M ⊆ F)
    (g : fixed M W) (Z : List V)
    (next : ∀ (G N : List (SetOf V)), closed H G (W ++ Z) → N.Nodup →
       N ⊆ G → N ⊆ M → fixed N (W ++ Z) → tree K t d G.length N.length) :
    tree K t (d + Z.length) F.length M.length := by
  exact mergeBits (prop:=tree K t) tree.fork c mnd m g Z next

def depth (t a b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, w =>
    let z := (w + t*a)*b
    depth t a b k (w+z) + z

theorem construct (loc : locality H a b K) (all : ∀ v, v ∈ D)
    (valid : compatible H R M W)
    (g : fixed M W) (targets : ∀ X ∈ M, maximal (avoids R) X)
    (n : ∀ X ∈ M, width R (pts W) X k) (ka : k ≤ a)
    (c : closed H F W) (nd : M.Nodup) (m : M ⊆ F) (s : W.length ≤ w) (t : Nat) :
    tree K t (depth t a b k w) F.length M.length := by
  induction k generalizing w W F M with
  | zero =>
    apply tree.one
    cases M with
    | nil => simp
    | cons x L =>
      cases L with
      | nil => simp
      | cons y T =>
        have hx : x ∈ x::y::T := by simp
        have hy : y ∈ x::y::T := by simp
        have e := leaf (n x hx) (targets x hx) (n y hy) (targets y hy) (g x hx y hy)
        exact ((List.nodup_cons.mp nd).1 (by simp [e])).elim
  | succ k ih =>
    rcases trials loc all valid g (fun X h => (targets X h).1) n ka c nd m t with ⟨_,h,l⟩|⟨Z,h,l⟩
    · exact .thin h l
    let z := (w+t*a)*b
    have hz : Z.length ≤ z :=
      Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.add_le_add_right s _))
    have r := reveal (K:=K) (t:=t) (d:=depth t a b k (w+z)) c nd m g Z
      (fun G N p j u v f =>
        ih (fun X hx E he liveE => valid X (v hx) E he
          (fun y hy w => liveE y hy (List.mem_append_left _ w))) f (fun X hx => targets X (v hx)) (fun X hx => l X (v hx)) (by omega)
          p j u (by rw [List.length_append]; omega))
    change tree K t (depth t a b k (w+z) + z) F.length M.length
    generalize depth t a b k (w+z) = d at r ⊢
    clear h
    have more : ∀ j, tree K t (d+Z.length+j) F.length M.length := by
      intro j
      induction j with
      | zero => exact r
      | succ _ p => exact pad p
    simpa only [Nat.add_assoc,Nat.add_sub_of_le hz] using more (z-Z.length)

theorem overlap (loc : locality H a b K) (all : ∀ v, v ∈ D)
    (indep : ∀ E, R E → avoids H E)
    (targets : ∀ X ∈ M, maximal (avoids R) X)
    (ranked : ∀ E, R E → ∃ L : List V, L.length ≤ a ∧ sub E (pts L))
    (c : closed H F []) (nd : M.Nodup) (m : M ⊆ F) (t : Nat) :
    (K+1)^t * M.length ≤ K^t * F.length + (K+1)^t * 2^(depth t a b a 0) := by
  apply aggregate
  apply construct loc all (W:=[]) (R:=R) (fun _ _ E h _ => indep E h)
    (by simp [fixed,agree]) targets _
    (Nat.le_refl a) c nd m (Nat.le_refl _)
  intro X _ E h _
  obtain ⟨L,n,s⟩ := ranked E h
  exact ⟨L,n,fun v hv _ => s v hv⟩

/-- A bounded list of neighbours for each vertex suffices for locality.
    In an r-uniform instance use a = r-1 and u = 1+(r-1)Δ. -/
theorem fromLists (N : V → List V) {u : Nat}
    (bound : ∀ v, (N v).length ≤ u)
    (self : ∀ v, v ∈ N v)
    (edge : ∀ E, H E → ∀ x, E x → ∀ y, E y → y ∈ N x) :
    locality H a (u*u) (2^(a*(u*u))-1) := by
  let two := fun (L : List V) => L.flatMap fun x => (N x).flatMap N
  have sz (L : List V) : (two L).length ≤ L.length * (u*u) :=
    upper _ fun v _ => Nat.le_trans (upper N (fun y _ => bound y))
      (Nat.mul_le_mul_right u (bound v))
  have hop (A : SetOf V) (v) (h : ring H A v) :
      ∃ w, A w ∧ w ∈ N v ∧ v ∈ N w := by
    rcases h with p|⟨e,m,i,w,j,l⟩
    · exact ⟨v,p,self _,self _⟩
    exact ⟨w,l,edge e m _ i _ j,edge e m _ j _ i⟩
  constructor
  · intro S
    refine ⟨two S,sz S,?_⟩
    intro A f v hv h
    obtain ⟨w,q,y,_⟩ := hop _ v h
    obtain ⟨x,g,j,_⟩ := hop _ w q
    exact f x g (List.mem_flatMap.mpr ⟨v,hv,List.mem_flatMap.mpr ⟨w,y,j⟩⟩)
  intro A L n p
  refine ⟨two L,?_,?_⟩
  · have t := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_trans (sz L) (Nat.mul_le_mul_right (u*u) n))
    omega
  intro v h
  obtain ⟨w,q,_,y⟩ := hop _ v h
  obtain ⟨x,g,_,j⟩ := hop _ w q
  exact List.mem_flatMap.mpr ⟨x,p x g,List.mem_flatMap.mpr ⟨w,j,y⟩⟩
end
end OverlapSelect
