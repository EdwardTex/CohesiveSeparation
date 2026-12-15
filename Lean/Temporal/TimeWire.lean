import OnlineDAG
import Cone

/- Undirected temporal events with an auxiliary orientation. We use
   timestamps solely as distances. Traversals need not increase in time. -/
namespace TimeWire
open SilentCore Cone
variable {V E I A : Type}

structure Stream (V E : Type) where
  src : E → V
  dst : E → V
  time : E → Nat

def close (d t u : Nat) := t ≤ u + d ∧ u ≤ t + d

namespace Stream
variable (G : Stream V E)
def atEnd (x : V) (e : E) := G.src e = x ∨ G.dst e = x
def near (d : Nat) (S : E → Prop) (e : E) (x : V) :=
  fun f => S f ∧ G.atEnd x f ∧ close d (G.time e) (G.time f)
def good (P : E → Prop) (d k : Nat) (S : E → Prop) :=
  ∀ e, S e → P e ∧ ∀ x, G.atEnd x e → Many k (G.near d S e x)
def member (P : E → Prop) (d k : Nat) (e : E) :=
  ∃ S, S e ∧ G.good P d k S
def flow (P S : E → Prop) :=
  ∀ e, S e → P e ∧ (∃ f, S f ∧ G.dst f = G.src e) ∧ (∃ f, S f ∧ G.src f = G.dst e)

structure Ports : Prop where
  left : ∀ e f, G.src e = G.src f → close 1 (G.time e) (G.time f) → e = f
  right : ∀ e f, G.dst e = G.dst f → close 1 (G.time e) (G.time f) → e = f
  meet : ∀ e f, G.dst e = G.src f → close 1 (G.time e) (G.time f)
  loop : ∀ e, G.src e ≠ G.dst e

variable {G} {P S : E → Prop}

theorem other {R : E → Prop} (e : E) (h : Many 2 R) : ∃ f, R f ∧ e ≠ f := by
  obtain ⟨f,m,u⟩ := h
  by_cases a : e = f 0
  · exact ⟨_,m 1,fun b => (by decide : (0:Fin 2) ≠ 1) (u _ _ (a.symm.trans b))⟩
  · exact ⟨_,m 0,a⟩

theorem two {R : E → Prop} {e f : E} (a : R e) (b : R f) (n : e ≠ f) :
    Many 2 R := by
  refine ⟨fun i => if i = 0 then e else f,fun i => ?_,fun i j => ?_⟩
  · dsimp only; split <;> assumption
  · dsimp only; split <;> split <;> intro h <;> first | omega | exact (n h).elim | exact (n h.symm).elim

theorem route (p : G.Ports) : G.good P 1 2 S ↔ G.flow P S := by
  constructor
  · intro g e m
    obtain ⟨v,c⟩ := g e m
    obtain ⟨a,⟨s,h,d⟩,n⟩ := other e (c _ (.inl rfl))
    obtain ⟨b,⟨t,k,f⟩,l⟩ := other e (c _ (.inr rfl))
    exact ⟨v,⟨a,s,h.resolve_left (fun q => n (p.left _ _ q.symm d))⟩,
      b,t,k.resolve_right (fun q => l (p.right _ _ q.symm f))⟩
  · intro g e m
    obtain ⟨v,⟨a,s,h⟩,⟨b,t,k⟩⟩ := g e m
    refine ⟨v,?_⟩
    rintro x (rfl|rfl)
    · have w := p.meet _ _ h
      exact two (e:=e) (f:=a) ⟨m,.inl rfl,by unfold close; omega⟩
        ⟨s,.inr h,w.2,w.1⟩ (by rintro rfl; exact p.loop _ h.symm)
    · exact two (e:=e) (f:=b) ⟨m,.inr rfl,by unfold close; omega⟩
        ⟨t,.inl k,p.meet _ _ k.symm⟩ (by rintro rfl; exact p.loop _ k)

theorem mono {d k D K : Nat} {e : E} (a : d ≤ D) (b : K ≤ k)
    (h : G.member P d k e) : G.member P D K e := by
  obtain ⟨S,m,g⟩ := h
  refine ⟨S,m,fun y t => ⟨(g y t).1,fun x z => ?_⟩⟩
  obtain ⟨f,l,u⟩ := (g y t).2 x z
  refine ⟨fun i => f (Fin.castLE b i),fun i => ?_,fun i j r => ?_⟩
  · obtain ⟨c,w,d1,d2⟩ := l (Fin.castLE b i)
    exact ⟨c,w,by dsimp only; omega,by dsimp only; omega⟩
  · have z := congrArg (@Fin.val k) (u _ _ r); exact Fin.ext z

theorem low {d k : Nat} {e : E} (m : P e) (h : k ≤ 1) : G.member P d k e := by
  refine mono (d:=d) (Nat.le_refl _) h ⟨P,m,fun f q => ⟨q,fun x v =>
    ⟨fun _ => f,fun _ => ⟨q,v,by simp [close]⟩,?_⟩⟩⟩
  intros; omega
end Stream

/- An arc name is allocated once in the sparse candidate graph. -/
structure Wiring (I A : Type) where
  tail : A → I
  head : A → I
  outBit : A → Bool
  inBit : A → Bool
  outPin : ∀ a b, tail a = tail b → outBit a = outBit b → a = b
  inPin : ∀ a b, head a = head b → inBit a = inBit b → a = b

inductive Place (I A : Type)
  | merge (i : I) | split (i : I)
  | u (a : A) | v (a : A) | w (a : A) | z (a : A)
inductive Event (I A : Type)
  | link (i : I)
  | go (a : A) | pre (a : A) | key (a : A) | post (a : A) | stop (a : A)
open Place Event

namespace Wiring
variable (D : Wiring I A)
def src : Event I A → Place I A
  | link i => merge i | go a => split (D.tail a) | pre a => u a
  | key a => v a | post a => w a | stop a => z a
def dst : Event I A → Place I A
  | link i => split i | go a => u a | pre a => v a
  | key a => w a | post a => z a | stop a => merge (D.head a)
def clock : Event I A → Nat
  | go a => if D.outBit a then 2 else 0
  | stop a => if D.inBit a then 2 else 0
  | key _ => 2
  | _ => 1
def net : Stream (Place I A) (Event I A) := ⟨D.src,D.dst,D.clock⟩

theorem pins : D.net.Ports := by
  constructor
  · rintro (_|a|a|a|a|a) (_|b|b|b|b|b) <;> simp [net,src,clock,close] <;> try exact fun e _ _ => e
    intro e l r
    exact D.outPin _ _ e (by cases x : D.outBit a <;> cases y : D.outBit b <;> simp_all)
  · rintro (_|a|a|a|a|a) (_|b|b|b|b|b) <;> simp [net,dst,clock,close] <;> try exact fun e _ _ => e
    intro e l r
    exact D.inPin _ _ e (by cases x : D.inBit a <;> cases y : D.inBit b <;> simp_all)
  · rintro (_|a|a|a|a|a) (_|b|b|b|b|b) <;> simp [net,src,dst,clock,close] <;>
      intros <;> split <;> decide
  · rintro (_|a|a|a|a|a) <;> simp [net,src,dst]

def present (B : A → Prop) : Event I A → Prop
  | key a => B a
  | _ => True
def graph (B : A → Prop) : Dig I := fun i j => ∃ a, B a ∧ D.tail a = i ∧ D.head a = j

variable {D} {B : A → Prop} {S : Event I A → Prop}

theorem project (h : D.net.flow (present B) S) :
    Closed (D.graph B) (fun i => S (link i)) := by
  intro i m
  obtain ⟨_,⟨e,t,p⟩,⟨f,q,b⟩⟩ := h (link i) m
  cases e <;> simp [net,dst,src] at p
  cases f <;> simp [net,dst,src] at b
  rename_i a c
  obtain ⟨_,_,⟨f1,u1,g1⟩⟩ := h _ q
  cases f1 <;> simp [net,dst,src] at g1
  subst_vars
  obtain ⟨_,_,⟨f2,u2,g2⟩⟩ := h _ u1
  cases f2 <;> simp [net,dst,src] at g2
  subst_vars
  obtain ⟨k,_,⟨f3,u3,g3⟩⟩ := h _ u2
  cases f3 <;> simp [net,dst,src] at g3
  subst_vars
  obtain ⟨_,_,⟨f4,u4,g4⟩⟩ := h _ u3
  cases f4 <;> simp [net,dst,src] at g4
  subst_vars
  obtain ⟨_,_,⟨f5,u5,g5⟩⟩ := h _ u4
  cases f5 <;> simp [net,dst,src] at g5
  subst_vars
  obtain ⟨_,⟨e1,l1,r1⟩,_⟩ := h _ t
  cases e1 <;> simp [net,dst,src] at r1
  subst_vars
  obtain ⟨_,⟨e2,l2,r2⟩,_⟩ := h _ l1
  cases e2 <;> simp [net,dst,src] at r2
  subst_vars
  obtain ⟨j,⟨e3,l3,r3⟩,_⟩ := h _ l2
  cases e3 <;> simp [net,dst,src] at r3
  subst_vars
  obtain ⟨_,⟨e4,l4,r4⟩,_⟩ := h _ l3
  cases e4 <;> simp [net,dst,src] at r4
  subst_vars
  obtain ⟨_,⟨e5,l5,r5⟩,_⟩ := h _ l4
  cases e5 <;> simp [net,dst,src] at r5
  subst_vars
  exact ⟨⟨_,u5,_,k,b,rfl⟩,_,l5,_,j,rfl,rfl⟩

def lift (D : Wiring I A) (B : A → Prop) (U : I → Prop) : Event I A → Prop
  | link i => U i
  | go a | pre a | key a | post a | stop a => B a ∧ U (D.tail a) ∧ U (D.head a)

theorem expand {U : I → Prop} (c : Closed (D.graph B) U) :
    D.net.flow (present B) (D.lift B U) := by
  rintro (i|a|a|a|a|a) h
  · obtain ⟨⟨j,n,a,k,r,g⟩,⟨l,p,b,d,q,t⟩⟩ := c _ h
    exact ⟨trivial,⟨stop b,⟨d,q.symm ▸ p,t.symm ▸ h⟩,congrArg merge t⟩,
      go a,⟨k,r.symm ▸ h,g.symm ▸ n⟩,congrArg Place.split r⟩
  · exact ⟨trivial,⟨link (D.tail a),h.2.1,rfl⟩,pre a,h,rfl⟩
  · exact ⟨trivial,⟨go a,h,rfl⟩,key a,h,rfl⟩
  · exact ⟨h.1,⟨pre a,h,rfl⟩,post a,h,rfl⟩
  · exact ⟨trivial,⟨key a,h,rfl⟩,stop a,h,rfl⟩
  · exact ⟨trivial,⟨post a,h,rfl⟩,link (D.head a),h.2.2,rfl⟩

theorem readout (D : Wiring I A) (B : A → Prop) (i : I) :
    D.net.member (present B) 1 2 (link i) ↔ Active (D.graph B) i := by
  constructor
  · rintro ⟨S,m,h⟩
    exact ⟨_,m,project ((Stream.route D.pins).mp h)⟩
  · rintro ⟨U,m,c⟩
    exact ⟨_,m,(Stream.route D.pins).mpr (expand c)⟩

theorem reaches (g : D.net.flow (present B) S) (e : Event I A) (m : S e) :
    ∃ i, S (link i) := by
  let rank : Event I A → Nat
    | link _ => 0 | go _ => 5 | pre _ => 4 | key _ => 3 | post _ => 2 | stop _ => 1
  induction e using (measure rank).wf.induction with
  | h e ih =>
    by_cases n : ∃ i, e = link i
    · obtain ⟨i,rfl⟩ := n
      exact ⟨i,m⟩
    obtain ⟨f,t,b⟩ := (g e m).2.2
    exact ih f (by change rank f < rank e; cases e <;> cases f <;> simp [rank,net,src,dst] at b n ⊢) t

theorem silent (D : Wiring I A) (B : A → Prop) (q : ∀ i, ¬Active (D.graph B) i)
    (e : Event I A) (a : present B e) (d k : Nat) (l : d ≤ 1) :
    D.net.member (present B) d k e ↔ k ≤ 1 := by
  refine ⟨fun m => ?_,Stream.low a⟩
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨S,s,p⟩ := Stream.mono l h m
  obtain ⟨i,t⟩ := reaches ((Stream.route D.pins).mp p) e s
  exact q i ((D.readout _ _).mp ⟨S,t,p⟩)

theorem query (D : Wiring I A) (B : A → Prop) {R : Dig I} {s t : I}
    {r : I → Nat} {N : Nat} (h : Ordered R r) (b : ∀ i, r i < N)
    (e : D.graph B = back R s t) :
    (D.net.member (present B) 1 2 (link s) ↔ Path R s t) ∧
    (¬Path R s t → ∀ x, present B x → ∀ d k, d ≤ 1 →
      (D.net.member (present B) d k x ↔ k ≤ 1)) := by
  rw [readout,e]
  exact ⟨⟨fun y => Classical.byContradiction fun n => negative h b n _ y,
    positive⟩,fun n => silent D B (by rw [e]; exact negative h b n)⟩
end Wiring
end TimeWire
