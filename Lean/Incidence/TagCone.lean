import BlockTools

/- At a triangle the counted key depends on the opposite vertex.
   The independent tags need not be preserved by graph symmetry. -/
namespace TagCone
open Cone
variable {V I K : Type}
abbrev Rel (V : Type) := V → V → Prop

def quota (b : I → Nat) (tag : I → V → K) (S : V → Prop) :=
  ∀ i, Many (b i) (fun k => ∃ v, S v ∧ tag i v = k)

variable {b : I → Nat} {tag : I → V → K} {G H : Rel V}
    {x z : V} {S T : V → Prop}

theorem mono (inc : ∀ v, S v → T v) (q : quota b tag S) : quota b tag T := by
  intro i
  apply BlockTools.mono _ (q i)
  rintro k ⟨v,p,e⟩
  exact ⟨v,inc v p,e⟩

def dense (G : Rel V) (b : I → Nat) (tag : I → V → K) (D S : V → Prop) :=
  ∀ v, S v → D v ∧ quota b tag (fun w => G v w ∧ S w)

def core (G : Rel V) (b : I → Nat) (tag : I → V → K) (D : V → Prop) (v : V) :=
  ∃ S, dense G b tag D S ∧ S v

def good (G : Rel V) (b : I → Nat) (tag : I → V → K) (F : Rel V) :=
  ∀ a c, F a c → G a c ∧ F c a ∧ quota b tag (fun w => F a w ∧ F c w)

def live (G : Rel V) (b : I → Nat) (tag : I → V → K) (a c : V) :=
  ∃ F, good G b tag F ∧ F a c

theorem greatest : good G b tag (live G b tag) := by
  rintro a c ⟨F,h,v⟩
  have r := h a c v
  exact ⟨r.1,⟨F,h,r.2.1⟩,mono (fun _ p => ⟨⟨F,h,p.1⟩,⟨F,h,p.2⟩⟩) r.2.2⟩

theorem restrict : live G b tag x z → core G b tag (G x) z := by
  rintro ⟨F,h,m⟩
  refine ⟨F x,fun v p => ?_,m⟩
  have d := h x v p
  exact ⟨d.1,mono (fun w r => ⟨(h v w r.2).1,r.1⟩) d.2.2⟩

-- Even containment of the receiver's neighbourhood suffices. This
-- handles the smaller neighbourhood just before a one-edge edit.
def covers (G : Rel V) (x y : V) := ∀ z, G x z → G y z

theorem expand (sym : ∀ a c, G a c → G c a)
    (peers : quota b tag (covers G x)) (d : dense G b tag (G x) S) :
    (∀ v, S v → live G b tag x v) ∧
    (∀ v w, S v → S w → G v w → live G b tag v w) := by
  let F : Rel V := fun v w =>
    (covers G x v ∧ S w) ∨ (S v ∧ covers G x w) ∨ (S v ∧ S w ∧ G v w)
  have h : good G b tag F := by
    rintro a c (⟨p,q⟩|⟨p,q⟩|⟨p,q,e⟩)
    · exact ⟨p _ (d c q).1,.inr (.inl ⟨q,p⟩),
        mono (fun _ r => ⟨.inl ⟨p,r.2⟩,.inr (.inr ⟨q,r.2,r.1⟩)⟩) (d c q).2⟩
    · exact ⟨sym _ _ (q _ (d a p).1),.inl ⟨q,p⟩,
        mono (fun _ r => ⟨.inr (.inr ⟨p,r.2,r.1⟩),.inl ⟨q,r.2⟩⟩) (d a p).2⟩
    · exact ⟨e,.inr (.inr ⟨q,p,sym a c e⟩),
        mono (fun _ r => ⟨.inr (.inl ⟨p,r⟩),.inr (.inl ⟨q,r⟩)⟩) peers⟩
  exact ⟨fun _ p => ⟨F,h,.inl ⟨fun _ r => r,p⟩⟩,
    fun _ _ p q e => ⟨F,h,.inr (.inr ⟨p,q,e⟩)⟩⟩

theorem localCore (sym : ∀ a c, G a c → G c a)
    (peers : quota b tag (covers G x)) :
    live G b tag x z ↔ core G b tag (G x) z := by
  refine ⟨restrict,?_⟩
  rintro ⟨_,d,m⟩
  exact (expand sym peers d).1 _ m

-- If a nonempty expansion survives, all old promotions cannot be
-- remote from the new edge. Remove that edge from the live set and
-- inspect a single lost triangle at any promoted edge.
def changed (H G : Rel V) (b : I → Nat) (tag : I → V → K) (a c : V) :=
  H a c ∧ live G b tag a c ∧ ¬live H b tag a c

theorem touch (sym : ∀ a c, H a c → H c a)
    (prom : ∃ a c, changed H G b tag a c) :
    ∃ a c w, changed H G b tag a c ∧ live G b tag a w ∧ live G b tag c w ∧ ¬H a w := by
  apply Classical.byContradiction
  intro no
  let F : Rel V := fun a c => live H b tag a c ∨ (H a c ∧ live G b tag a c)
  have h : good H b tag F := by
    intro a c p
    by_cases e : live H b tag a c
    · have r := greatest a c e
      exact ⟨r.1,.inl r.2.1,mono (fun _ s => ⟨.inl s.1,.inl s.2⟩) r.2.2⟩
    obtain ⟨q,u⟩ := Or.resolve_left p e
    have r := greatest a c u
    refine ⟨q,.inr ⟨sym _ _ q,r.2.1⟩,mono ?_ r.2.2⟩
    rintro w ⟨l,m⟩
    have first : H a w := Classical.byContradiction fun n =>
      no ⟨a,c,w,⟨q,u,e⟩,l,m,n⟩
    have last : H c w := Classical.byContradiction fun n =>
      no ⟨c,a,w,⟨sym _ _ q,r.2.1,fun k => e (greatest _ _ k).2.1⟩,m,l,n⟩
    exact ⟨.inr ⟨first,l⟩,.inr ⟨last,m⟩⟩
  obtain ⟨a,c,q,u,e⟩ := prom
  exact e ⟨F,h,.inr ⟨q,u⟩⟩

end TagCone
