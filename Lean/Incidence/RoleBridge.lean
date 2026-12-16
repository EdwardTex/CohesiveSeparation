import Std

namespace RoleBridge

-- Work on the productive alphabet. A position may receive at most one role.
variable {A I : Type} {R : I → A → A → A → Prop} {k : I → Nat} {S : A → I → Prop}

structure Table (R : I → A → A → A → Prop) (k : I → Nat) : Prop where
  sym : ∀ {i a b c}, R i a b c → R i a c b
  exclusive : ∀ {i j a b c}, R i a b c → R j a b c → i = j
  used : ∀ a i, ∃ b c, R i a b c
  other : ∀ i : I, ∃ j, j ≠ i
  pos : ∀ i, 1 ≤ k i

structure Sink (R : I → A → A → A → Prop) (k : I → Nat) (S : A → I → Prop)
    : Prop extends Table R k where
  seed : ∃ a i, S a i
  close : ∀ {a i b c j}, S a i → R i a b c → (¬R j b a c ∨ 2 ≤ k j) → S b j

theorem cut (h : Table R k) (a : A) (i : I) :
    ∃ b c z, R i a b c ∧ ¬R i a z c := by
  obtain ⟨j,d⟩ := h.other i
  obtain ⟨z,w,p⟩ := h.used a j
  obtain ⟨b,c,q⟩ := h.used a i
  by_cases y : R i a z c
  · exact ⟨c,z,w,h.sym y,fun n => d (h.exclusive p (h.sym n))⟩
  exact ⟨b,c,z,q,y⟩

theorem free (h : Table R k) (i : I) (a b c : A) : ∃ j, ¬ R j a b c := by
  by_cases v : R i a b c
  · obtain ⟨j,p⟩ := h.other i
    exact ⟨j,fun u => p (h.exclusive u v)⟩
  exact ⟨i,v⟩

-- Every specified non-unit role can occur at a strict entrance.
theorem entrance (h : Sink R k S) (i : I) (big : 2 ≤ k i) :
    ∃ a j b c, S a j ∧ R j a b c ∧ ¬R i b a c := by
  obtain ⟨a,j,s⟩ := h.seed
  obtain ⟨b,c,p⟩ := h.used a j
  obtain ⟨l,d⟩ := h.other i
  by_cases v : R i b a c
  · have t := h.close s p (j:=l) (.inl (fun y => d (h.exclusive y v)))
    obtain ⟨u,w,f⟩ := h.used b l
    by_cases z : R i u b w
    · exact ⟨u,i,b,w,h.close t f (.inr big),z,fun x => d (h.exclusive f x)⟩
    exact ⟨b,l,u,w,t,f,z⟩
  exact ⟨a,j,b,c,s,p,v⟩

-- The middle record can reserve a continuation even if both choices
-- on the switched pair would send a key to the same role.
def spare (R : I → A → A → A → Prop) (k : I → Nat) (j : I) (c a b z : A) :=
  (¬ R j c a b ∧ ¬ R j c a z) ∨
  (2 ≤ k j ∧ ¬ (R j c a b ∧ R j c a z))

theorem middle (h : Table R k) (i : I) (big : 2 ≤ k i) (c a b z : A) :
    ∃ j, spare R k j c a b z := by
  by_cases r : R i c a b ∧ R i c a z
  · obtain ⟨j,d⟩ := h.other i
    exact ⟨j,.inl ⟨fun t => d (h.exclusive t r.1),fun t => d (h.exclusive t r.2)⟩⟩
  exact ⟨i,.inr ⟨big,r⟩⟩

theorem control (h : Sink R k S) (i : I) (big : 2 ≤ k i) :
    ∃ u l f a b c z j d e m,
      S u l ∧ R l u a f ∧ ¬R i a u f ∧ S a i ∧ R i a b c ∧ ¬R i a z c ∧
      S c j ∧ spare R k j c a b z ∧ R j c d e ∧ ¬R m d c e ∧ S d m := by
  obtain ⟨u,l,a,f,o,p,n⟩ := entrance h i big
  have s := h.close o p (.inl n)
  obtain ⟨b,c,z,r,t⟩ := cut h.toTable a i
  obtain ⟨j,q⟩ := middle h.toTable i big c a b z
  have y := h.close s (h.sym r) (j:=j) (q.imp And.left And.left)
  obtain ⟨d,e,v⟩ := h.used c j
  obtain ⟨m,w⟩ := free h.toTable i d c e
  exact ⟨u,l,f,a,b,c,z,j,d,e,m,o,p,n,s,r,t,y,q,v,w,h.close y v (.inl w)⟩

-- For unit roles, either an alternative can be independently supplied
-- off a given view or every view is shared up to a permutation.
theorem partitions (h : Table R k) :
    (∃ a i z, ∀ j, ∃ b c, R j z b c ∧ ¬R i a b c) ∨
    (∀ a i z, ∃ j, ∀ b c, R i a b c ↔ R j z b c) := by
  classical
  by_cases v : ∃ a i z, ∀ j, ∃ b c, R j z b c ∧ ¬R i a b c
  · exact .inl v
  have sub : ∀ a i z, ∃ j, ∀ b c, R j z b c → R i a b c := by
    intro a i z
    apply Classical.byContradiction
    intro no
    refine v ⟨a,i,z,fun j => ?_⟩
    apply Classical.byContradiction
    intro miss
    exact no ⟨j,fun b c p => Classical.byContradiction fun n => miss ⟨b,c,p,n⟩⟩
  right
  intro a i z
  obtain ⟨j,r⟩ := sub a i z
  obtain ⟨l,s⟩ := sub z j a
  obtain ⟨b,c,p⟩ := h.used a l
  have eq := h.exclusive p (r b c (s b c p))
  subst l
  exact ⟨j,fun b c => ⟨s b c,r b c⟩⟩

theorem residual {b p n out : Nat} (h : p+1 ≤ b) (used : n ≤ p)
    (atMost : out ≤ 1) :
    b ≤ b-p-1+n+out ↔ n=p ∧ out=1 := by omega

end RoleBridge
