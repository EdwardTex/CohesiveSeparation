import TileGeometry

/- One guard per clause. All guards must be met. A single live input
   suffices at each guard. The empty guard set implements constant true. -/
namespace TileCircuit
open TilePeel SilentCore
variable {V E F G : Type}
structure Circuit (V G : Type) where
  asks : V → G → Prop
  input : G → V → Prop
  rank : V → Nat
  decreases : ∀ i g j, asks i g → input g j → rank j < rank i
def Eval (D : Circuit V G) (T : V → Prop) :=
  ∀ i, T i ↔ ∀ g, D.asks i g → ∃ j, D.input g j ∧ T j

structure Wiring (D : Circuit V G) (I : F → E → Prop) (own : F → V)
    (diff : F → F → Prop) : Prop where
  connected : ∀ a b, own a = own b → Path (Tie I) a b
  guard : ∀ i g, D.asks i g → ∃ a e, own a = i ∧ I a e ∧
    ∀ b, I b e → b ≠ a → D.input g (own b)
  support : ∀ a e, I a e →
    (∃ b, I b e ∧ diff b a ∧ own b = own a) ∨
    (∃ g, D.asks (own a) g ∧ ∀ j, D.input g j → ∃ b, I b e ∧ diff b a ∧ own b = j)

variable {D : Circuit V G} {I : F → E → Prop} {own : F → V} {T : V → Prop}
  {diff : F → F → Prop} {B : Inventory I} {i : V} {e : E} {col : F → Bool}

theorem sound (w : Wiring D I own diff) (ev : Eval D T) (m : Mark I own e i)
    {r : Nat} (h : Member B (fun _ => True) r (r+2) e) : T i := by
  obtain ⟨X,x,s⟩ := h
  have sel : ∀ j, (∃ a, own a = j ∧ Full I X a) → T j := by
    intro j
    induction j using (measure D.rank).wf.induction with
    | h j ih =>
      rintro ⟨a,l,y⟩
      apply (ev j).mpr
      intro g ask
      obtain ⟨b,f,p,v,z⟩ := w.guard _ _ ask
      have fb := spread s y (w.connected a b (l.trans p.symm))
      obtain ⟨c,n,d,k⟩ := sibling s fb v
      exact ⟨own c,z c n d,ih _ (D.decreases _ _ _ ask (z c n d)) ⟨c,rfl,k⟩⟩
  have u := (s _ x).2
  obtain ⟨a,_,p,_⟩ := (pair (B.unique X e)).mp (by omega)
  obtain ⟨l,f⟩ := (B.mem _ _ _).mp p
  exact sel _ ⟨a,m.2 a l,f⟩

def choose (I : F → E → Prop) (own : F → V) (T : V → Prop) (f : E) :=
  ∃ a, I a f ∧ T (own a)

theorem witnesses (w : Wiring D I own diff) (ev : Eval D T)
    (B : Inventory I) {f : E} (p : choose I own T f) :
    ∃ a b, a ∈ B.cells (choose I own T) f ∧ b ∈ B.cells (choose I own T) f ∧ diff b a := by
  obtain ⟨a,l,u⟩ := p
  have alt : ∃ b, I b f ∧ diff b a ∧ T (own b) := by
    rcases w.support a f l with ⟨b,n,d,z⟩|⟨g,ask,h⟩
    · exact ⟨b,n,d,z.symm ▸ u⟩
    obtain ⟨j,k,t⟩ := (ev _).mp u g ask
    obtain ⟨b,n,d,z⟩ := h j k
    exact ⟨b,n,d,z.symm ▸ t⟩
  obtain ⟨b,n,d,y⟩ := alt
  exact ⟨a,b,(B.mem _ _ _).mpr ⟨l,fun _ v => ⟨a,v,u⟩⟩,
    (B.mem _ _ _).mpr ⟨n,fun _ v => ⟨b,v,y⟩⟩,d⟩

theorem scalar (w : Wiring D I own (fun b a => b ≠ a)) (ev : Eval D T)
    (B : Inventory I) (m : Mark I own e i) (r : Nat) :
    Member B (fun _ => True) r (r+2) e ↔ T i := by
  refine ⟨sound w ev m,fun t => ?_⟩
  obtain ⟨a,y⟩ := m.1
  refine ⟨choose I own T,⟨a,y,(m.2 a y).symm ▸ t⟩,fun f p => ⟨trivial,?_⟩⟩
  obtain ⟨u,v,g,h,d⟩ := witnesses w ev B p
  exact Nat.add_le_add_left ((pair (B.unique _ _)).mpr ⟨v,u,h,g,d⟩) r

theorem directed (w : Wiring D I own (fun b a => col b ≠ col a)) (ev : Eval D T)
    (B : Inventory I) (m : Mark I own e i) (base : Bool → Nat) :
    InMixed B (fun _ => True) col base (plus base) e ↔ T i := by
  constructor
  · rintro ⟨X,x,h⟩
    exact sound w ev m (B:=B) (r:=0) ⟨X,x,erase h⟩
  · intro t
    obtain ⟨a,y⟩ := m.1
    refine ⟨choose I own T,⟨a,y,(m.2 a y).symm ▸ t⟩,paint_iff.mpr
      (fun f p => ⟨trivial,fun c => ?_⟩)⟩
    obtain ⟨u,v,g,h,d⟩ := witnesses w ev B p
    obtain ⟨l,k⟩ := (B.mem _ _ _).mp g
    obtain ⟨n,z⟩ := (B.mem _ _ _).mp h
    by_cases eq : col u = c
    · exact ⟨u,l,k,eq⟩
    · refine ⟨v,n,z,?_⟩
      cases cu : col u <;> cases cv : col v <;> cases c <;> simp_all
end TileCircuit
