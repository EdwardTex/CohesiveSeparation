import TimeWire

namespace TimeWire.Pad
open Stream SilentCore Cone
variable {V E : Type}
inductive Point (V : Type)
  | port (x : V) | twin (x : V) | leaf (x : V) (b : Bool)
inductive Token (V E : Type)
  | orig (e : E) | add (x : V) (b c : Bool)
open Point Token

def pad (G : Stream V E) : Stream (Point V) (Token V E) where
  src
    | orig e => port (G.src e)
    | add x false _ => port x
    | add x true _ => twin x
  dst
    | orig e => port (G.dst e)
    | add x _ c => leaf x c
  time
    | orig e => G.time e
    | add _ false _ => 0
    | add _ true _ => 2
def active (P : E → Prop) : Token V E → Prop
  | orig e => P e
  | add .. => True

variable {G : Stream V E} {P : E → Prop} {S : Token V E → Prop} {d k : Nat}

theorem privateEnd (h : (pad G).good (active P) d k S)
    {x : V} {b c : Bool} (m : S (add x b c)) :
    k ≤ 2 ∧ (d ≤ 1 → k ≤ 1) := by
  obtain ⟨f,a,n⟩ := (h _ m).2 (leaf x c) (.inr rfl)
  have shape (i : Fin k) : ∃ z, f i = add x z c ∧ (d ≤ 1 → z = b) := by
    have v := (a i).2
    cases e : f i with
    | orig t => simp [e,atEnd,pad] at v
    | add y z w =>
      refine ⟨z,?_⟩
      cases b <;> cases z <;> simp [e,atEnd,pad,close] at v ⊢ <;> grind
  constructor
  · by_cases l : k ≤ 2
    · exact l
    let i : Fin k := ⟨0,by omega⟩
    let j : Fin k := ⟨1,by omega⟩
    let r : Fin k := ⟨2,by omega⟩
    obtain ⟨p,g,_⟩ := shape i
    obtain ⟨q,t,_⟩ := shape j
    obtain ⟨u,s,_⟩ := shape r
    have a1 : p ≠ q := by rintro rfl; have := n _ _ (g.trans t.symm); simp [i,j] at this
    have a2 : p ≠ u := by rintro rfl; have := n _ _ (g.trans s.symm); simp [i,r] at this
    have a3 : q ≠ u := by rintro rfl; have := n _ _ (t.trans s.symm); simp [j,r] at this
    cases p <;> cases q <;> cases u <;> contradiction
  · intro l
    by_cases e : k ≤ 1
    · exact e
    obtain ⟨p,g,u⟩ := shape ⟨0,by omega⟩
    obtain ⟨q,t,v⟩ := shape ⟨1,by omega⟩
    rw [u l] at g
    rw [v l] at t
    have := n _ _ (g.trans t.symm)
    exact (Nat.zero_ne_one (congrArg Fin.val this)).elim

theorem restrict (h : (pad G).good (active P) d k S)
    (a : ∀ x b c, ¬ S (add x b c)) :
    G.good P d k (fun e => S (orig e)) := by
  intro e m
  refine ⟨(h _ m).1,fun x u => ?_⟩
  have l : (pad G).atEnd (port x) (orig e) := by simpa [atEnd,pad] using u
  apply mapMany (k:=k) (P:=(pad G).near d S (orig e) (port x))
    (fun t w => t = orig w) _ (by intro v w y g j; exact g.trans j.symm) ((h _ m).2 _ l)
  rintro (z|⟨x,b,c⟩) g
  · exact ⟨z,by simpa [near,atEnd,pad] using g,rfl⟩
  · exact (a _ _ _ g.1).elim

theorem lowScale (l : d ≤ 1) (b : 2 ≤ k) (e : E) :
    (pad G).member (active P) d k (orig e) ↔ G.member P d k e := by
  constructor
  · rintro ⟨S,m,h⟩
    exact ⟨_,m,restrict h (fun _ _ _ t => by have := (privateEnd h t).2 l; omega)⟩
  · rintro ⟨T,m,h⟩
    let S : Token V E → Prop := fun t => ∃ f, T f ∧ t = orig f
    refine ⟨S,⟨_,m,rfl⟩,?_⟩
    rintro _ ⟨f,t,rfl⟩
    refine ⟨(h _ t).1,fun x u => ?_⟩
    obtain ⟨y,rfl,v⟩ : ∃ y, x = port y ∧ G.atEnd y f := by
      rcases u with rfl|rfl
      · exact ⟨_,rfl,.inl rfl⟩
      · exact ⟨_,rfl,.inr rfl⟩
    apply mapMany (fun w z => z = orig w) _ (by intro u w z i j; exact Token.orig.inj (i.symm.trans j))
      ((h _ t).2 y v)
    rintro z ⟨p,q,r⟩
    exact ⟨orig z,⟨⟨_,p,rfl⟩,by simpa [atEnd,pad] using q,r⟩,rfl⟩

theorem high (l : 2 ≤ d) (b : ∀ e, G.time e ≤ 2) (e : Token V E)
    (v : active P e) : (pad G).member (active P) d 2 e := by
  have time : ∀ t, (pad G).time t ≤ 2 := by
    rintro (f|⟨x,(_|_),c⟩)
    · exact b f
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have support (x : Point V) (t : Token V E) : Many 2 ((pad G).near d (active P) t x) := by
    have c (u) : close d ((pad G).time t) ((pad G).time u) := by
      have := time t; have := time u; unfold close; omega
    cases x with
    | port i =>
      exact two (e:=add i false false) (f:=add i false true)
        ⟨trivial,.inl rfl,c _⟩ ⟨trivial,.inl rfl,c _⟩ (by simp)
    | twin i =>
      exact two (e:=add i true false) (f:=add i true true)
        ⟨trivial,.inl rfl,c _⟩ ⟨trivial,.inl rfl,c _⟩ (by simp)
    | leaf i j =>
      exact two (e:=add i false j) (f:=add i true j)
        ⟨trivial,.inr rfl,c _⟩ ⟨trivial,.inr rfl,c _⟩ (by simp)
  exact ⟨active P,v,fun t m => ⟨m,fun x _ => support x t⟩⟩

variable {I A : Type}
open Place Event Wiring

theorem noThree (D : Wiring I A) (B : A → Prop) (d : Nat) (e : Event I A) :
    ¬D.net.member (present B) d 3 e := by
  rintro ⟨T,m,h⟩
  have sparse (x : Place I A) (a b : Event I A)
      (cover : ∀ f, D.net.atEnd x f → f = a ∨ f = b) :
      ∀ f, T f → ¬ D.net.atEnd x f := by
    intro f t i
    obtain ⟨s,p,n⟩ := (h _ t).2 _ i
    have u := fun z => cover _ (p z).2.1
    have r := u 0; have w := u 1; have v := u 2
    have d1 : s 0 ≠ s 1 := fun g => (by decide : (0:Fin 3) ≠ 1) (n _ _ g)
    have d2 : s 0 ≠ s 2 := fun g => (by decide : (0:Fin 3) ≠ 2) (n _ _ g)
    have d3 : s 1 ≠ s 2 := fun g => (by decide : (1:Fin 3) ≠ 2) (n _ _ g)
    grind
  have U (a : A) := sparse (u a) (go a) (pre a) (by cases · <;> simp [atEnd,net,Wiring.src,Wiring.dst])
  have Vv (a : A) := sparse (v a) (pre a) (key a) (by cases · <;> simp [atEnd,net,Wiring.src,Wiring.dst])
  have W (a : A) := sparse (w a) (key a) (post a) (by cases · <;> simp [atEnd,net,Wiring.src,Wiring.dst])
  have Z (a : A) := sparse (z a) (post a) (stop a) (by cases · <;> simp [atEnd,net,Wiring.src,Wiring.dst])
  cases e with
  | go a => exact U a _ m (.inr rfl)
  | pre a => exact U a _ m (.inl rfl)
  | key a => exact Vv a _ m (.inl rfl)
  | post a => exact W a _ m (.inl rfl)
  | stop a => exact Z a _ m (.inl rfl)
  | link i =>
    obtain ⟨s,p,n⟩ := (h _ m).2 _ (.inl rfl)
    have l (j) : s j = link i := by
      obtain ⟨t,v,_⟩ := p j
      cases g : s j <;> rw [g] at t v <;> simp [atEnd,net,Wiring.src,Wiring.dst] at v ⊢
      · exact v
      · exact (Z _ _ t (.inl rfl)).elim
    exact (by decide : (0:Fin 3) ≠ 1) (n _ _ ((l 0).trans (l 1).symm))

theorem silent (D : Wiring I A) (B : A → Prop) (q : ∀ i, ¬Active (D.graph B) i)
    (e : Token (Place I A) (Event I A)) (a : active (present B) e) (d k : Nat) :
    (pad D.net).member (active (present B)) d k e ↔ k ≤ 1 ∨ (2 ≤ d ∧ k ≤ 2) := by
  constructor
  · intro m
    by_cases l : k ≤ 1
    · exact .inl l
    obtain ⟨S,u,h⟩ := m
    have small : k ≤ 2 := by
      apply Nat.le_of_not_lt
      intro b
      have r := restrict h (fun _ _ _ t => Nat.not_le.mpr b (privateEnd h t).1)
      cases e with
      | orig j => exact noThree D B d j (Stream.mono (Nat.le_refl _) b ⟨_,u,r⟩)
      | add x y z => exact Nat.not_le.mpr b (privateEnd h u).1
    refine .inr ⟨?_,small⟩
    apply Nat.le_of_not_lt
    intro v
    cases e with
    | orig j =>
      have f := (lowScale (G:=D.net) (P:=present B) (by omega : d ≤ 1) (by omega : 2 ≤ k) j).mp ⟨S,u,h⟩
      exact l ((D.silent B q j a d k (by omega)).mp f)
    | add x y z => exact l ((privateEnd h u).2 (by omega))
  · rintro (b|⟨u,v⟩)
    · exact Stream.low a b
    · exact Stream.mono (Nat.le_refl d) v (high u
        (by rintro (i|j|j|j|j|j) <;> simp [net,clock] <;> split <;> decide) e a)
end TimeWire.Pad
