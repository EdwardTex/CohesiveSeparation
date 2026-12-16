import TagWalk

/- A key is either supplied without further recursion, or by a live
   neighbour. A terminal key can coincide with a neighbour's key. -/
namespace PairWalk
open TagCone
variable {V K : Type}
structure Link (V K : Type) where
  key : V → K
  edge : Rel V
  symm : ∀ x y, edge x y → edge y x
  fixed : V → K → Prop

variable (L : Link V K)

def offer (S : V → Prop) (x : V) (k : K) :=
  L.fixed x k ∨ ∃ y, L.edge x y ∧ L.key y = k ∧ S y

def pair (P : K → Prop) := ∃ a b, P a ∧ P b ∧ a ≠ b

def core (x : V) :=
  ∃ S : V → Prop, S x ∧ ∀ a, S a → pair (offer L S a)

def stop (k : K) (x : V) := ∃ i, i ≠ k ∧ L.fixed x i

def go (R : K → V → Prop) (k : K) (x : V) :=
  stop L k x ∨ ∃ y, L.edge x y ∧ L.key y ≠ k ∧ R (L.key x) y

def run (k : K) (x : V) :=
  ∃ R, R k x ∧ ∀ i a, R i a → go L R i a

def start (x : V) (k : K) :=
  L.fixed x k ∨ ∃ y, L.edge x y ∧ L.key y = k ∧ run L (L.key x) y

variable {L} {x y : V} {i k : K}

theorem unfoldRun (h : run L k x) : go L (run L) k x := by
  obtain ⟨R,m,u⟩ := h
  rcases u k x m with s|⟨a,e,n,t⟩
  · exact .inl s
  exact .inr ⟨a,e,n,R,t,u⟩

theorem extend (h : start L x i) (n : i ≠ k) : run L k x := by
  refine ⟨fun j a => (j = k ∧ a = x) ∨ run L j a,.inl ⟨rfl,rfl⟩,?_⟩
  rintro j a (⟨rfl,rfl⟩|t)
  · rcases h with s|⟨b,e,rfl,r⟩
    · exact .inl ⟨_,n,s⟩
    exact .inr ⟨b,e,n,.inr r⟩
  rcases unfoldRun t with s|⟨b,e,p,r⟩
  · exact .inl s
  exact .inr ⟨b,e,p,.inr r⟩

theorem follow (h : start L x i) (t : start L x k) (n : i ≠ k) :
    offer L (fun a => pair (start L a)) x i := by
  rcases h with f|⟨b,e,rfl,r⟩
  · exact .inl f
  have back : start L b (L.key x) := .inr ⟨x,L.symm _ _ e,rfl,extend t n.symm⟩
  refine .inr ⟨b,e,rfl,?_⟩
  rcases unfoldRun r with ⟨j,p,f⟩|⟨c,g,p,u⟩
  · exact ⟨j,_,.inl f,back,p⟩
  exact ⟨_,_,.inr ⟨c,g,rfl,u⟩,back,p⟩

theorem walk : core L x ↔ pair (start L x) := by
  constructor
  · rintro ⟨S,m,h⟩
    have r : ∀ a, S a → ∀ j, run L j a := by
      intro a p j
      refine ⟨fun _ b => S b,p,fun l b q => ?_⟩
      obtain ⟨i,k,v,w,n⟩ := h b q
      have aux : ∀ z, offer L S b z → z ≠ l → go L (fun _ c => S c) l b := by
        rintro z (f|⟨c,g,rfl,u⟩) d
        · exact .inl ⟨_,d,f⟩
        exact .inr ⟨_,g,d,u⟩
      by_cases e : k = l
      · exact aux i v (e ▸ n)
      exact aux k w e
    have lift : ∀ z, offer L S x z → start L x z := by
      rintro z (f|⟨c,g,p,u⟩)
      · exact .inl f
      exact .inr ⟨c,g,p,r c u _⟩
    obtain ⟨a,b,u,v,n⟩ := h x m
    exact ⟨a,b,lift a u,lift b v,n⟩
  intro p
  refine ⟨fun a => pair (start L a),p,?_⟩
  rintro a ⟨j,l,u,v,n⟩
  exact ⟨j,l,follow u v n,follow v u n.symm,n⟩

-- Compress only the interior of a walk. Test its last step on the
-- original neighbour, since fixed keys need not respect domination.
variable (L) (r : V → V)

def escape (k : K) (x : V) :=
  stop L k x ∨ ∃ y, L.edge x y ∧ L.key y ≠ k ∧ stop L (L.key x) y

def short (k : K) (x : V) :=
  ∃ R : K → V → Prop, R k x ∧ ∀ j a, R j a →
    escape L j a ∨ ∃ b, L.edge a b ∧ L.key b ≠ j ∧ R (L.key a) (r b)

structure Top : Prop where
  same : ∀ a, L.key (r a) = L.key a
  up : ∀ a b, L.edge a b → L.edge (r a) b

theorem compress (t : Top L r) : run L k x ↔ short L r k x := by
  classical
  constructor
  · intro h
    let R := fun j a => run L j a ∨ ∃ v, r v = a ∧ run L j v ∧ ¬stop L j v
    refine ⟨R,.inl h,?_⟩
    have step : ∀ j a b, L.edge a b → L.key b ≠ j → run L (L.key a) b →
        escape L j a ∨ ∃ c, L.edge a c ∧ L.key c ≠ j ∧ R (L.key a) (r c) := by
      intro j a b e n u
      by_cases q : stop L (L.key a) b
      · exact .inl (.inr ⟨b,e,n,q⟩)
      exact .inr ⟨b,e,n,.inr ⟨b,rfl,u,q⟩⟩
    rintro j a (u|⟨v,rfl,u,n⟩)
    · rcases unfoldRun u with f|⟨b,e,m,d⟩
      · exact .inl (.inl f)
      exact step j a b e m d
    obtain ⟨b,e,m,d⟩ := (unfoldRun u).resolve_left n
    exact step j (r v) b (t.up _ _ e) m (by rw [t.same]; exact d)
  rintro ⟨R,h,u⟩
  refine ⟨fun j a => R j a ∨ stop L j a,.inl h,?_⟩
  rintro j a (p|f)
  · rcases u j a p with (f|⟨b,e,m,d⟩)|⟨b,e,m,d⟩
    · exact .inl f
    · exact .inr ⟨b,e,m,.inr d⟩
    exact .inr ⟨r b,L.symm _ _ (t.up _ _ (L.symm _ _ e)),by rw [t.same]; exact m,.inl d⟩
  exact .inl f

end PairWalk
