import FaceJump
import FaceSquare

namespace FacePairing
open DeltaFamily FaceCount FaceProduct FaceBranch FaceSlope FaceCube Cone
open FaceSquare (Law only)
open Mass (num)
variable {V : Type} {D : List V} {C F : Family V} {X Y A B U T : SetOf V}
  {w n d k q : Nat} {x y : V}

def Few (C : Family V) :=
  ∀ x, used C x → ¬Many 3 (fun T => C T ∧ ¬T x)

def misses (C : Family V) (x : V) := fun T => C T ∧ ¬T x

theorem third (h : Few C) (u : used C x) (a : misses C x A) (b : misses C x B)
    (e : A ≠ B) (t : misses C x T) : T=A ∨ T=B := by
  apply Classical.byContradiction
  intro no
  have one : Many 1 (fun W => W=B) := ⟨fun _ => B,fun _ => rfl,fun _ _ _ => by omega⟩
  apply h x u
  apply BlockTools.mono _ (BlockTools.addOne T (BlockTools.addOne A one e) no)
  rintro W (rfl|rfl|rfl)
  · exact t
  · exact a
  exact b

def pairCover (C : Family V) (Y : SetOf V) :=
  ¬occurs C Y ∧ ∀ x, Y x → ∀ T, misses C x T → sub (drop Y x) T

theorem disjoint (g : Ground D) (h : Few C) (m : Many (2*w) C)
    (l : num D Y ≤ w) (i : sub Y (used C)) (bad : ¬occurs C Y) :
    pairCover C Y ∧ ∀ x, Y x → Many 2 (misses C x) := by
  have two (x) (p : Y x) : Many 2 (fun T => misses C x T ∧ sub (drop Y x) T) := by
    apply Classical.byContradiction
    intro no
    obtain ⟨R,r,s⟩ := shortlist no
    have lists (y : V) : ∃ L : List (SetOf V), L.length ≤ 2 ∧ ∀ T, Y y → misses C y T → T ∈ L := by
      by_cases b : Y y
      · obtain ⟨L,a,t⟩ := shortlist (h y (i _ b))
        exact ⟨_,a,fun _ _ j => t _ j⟩
      exact ⟨[],by simp,fun _ f => (b f).elim⟩
    let f := fun v => Classical.choose (lists v)
    let L := MoonBound.inside D (drop Y x)
    have bound := NetRoute.flat (L:=L) (f:=f) (b:=2) (fun v _ => (Classical.choose_spec (lists v)).1)
    have le := BlockTools.bound (xs:=R++L.flatMap f) m (by
      intro T t
      apply List.mem_append.mpr
      by_cases a : sub (drop Y x) T
      · exact .inl (s _ ⟨⟨t,FaceRows.avoid bad ⟨t,a⟩⟩,a⟩)
      right
      apply Classical.byContradiction
      intro n
      exact a (fun v j => Classical.byContradiction fun k => n
        (List.mem_flatMap.mpr ⟨v,Mass.mem.mpr ⟨g.all _,j⟩,(Classical.choose_spec (lists v)).2 T j.1 ⟨t,k⟩⟩)))
    rw [List.length_append] at le
    have z : L.length+1=num D Y := FaceRows.minus g p
    omega
  refine ⟨⟨bad,?_⟩,fun x p => BlockTools.mono (fun _ t => t.1) (two x p)⟩
  intro x p T t
  obtain ⟨A,B,a,b,e⟩ := HubTruss.pair (two x p)
  rcases third h (i _ p) a.1 b.1 e t with rfl|rfl
  · exact a.2
  exact b.2

structure Tight (C : Family V) : Prop where
  few : Few C
  anti : ∀ W U, C W → C U → sub W U → W=U
  rows : Many 2 C
  cover : ∀ X, sub X (used C) → ¬occurs C X →
    ∃ Y, sub Y X ∧ pairCover C Y ∧ ∀ x, Y x → Many 2 (misses C x)

theorem mate (t : Tight C) (u : used C x) (a : misses C x A) :
    ∃ B, misses C x B ∧ B ≠ A := by
  have bad : ¬occurs C (put A x) := by
    rintro ⟨T,r,i⟩
    have eq := t.anti _ _ a.1 r (fun _ b => i _ (.inl b))
    exact a.2 (eq.symm ▸ i _ (.inr rfl))
  obtain ⟨Y,i,h,v⟩ := t.cover _ (fun _ p => p.elim (fun j => ⟨_,a.1,j⟩) (fun e => e.symm ▸ u)) bad
  have y : Y x := Classical.byContradiction fun n => h.1
    ⟨_,a.1,fun _ j => (i _ j).resolve_right (fun e => n (e ▸ j))⟩
  obtain ⟨B,T,b,r,e⟩ := HubTruss.pair (v x y)
  by_cases j : B=A
  · exact ⟨_,r,fun f => e (j.trans f.symm)⟩
  exact ⟨_,b,j⟩

def adj (C : Family V) (A B : SetOf V) :=
  A ≠ B ∧ ∃ x, used C x ∧ misses C x A ∧ misses C x B

theorem sym (e : adj C A B) : adj C B A := by
  obtain ⟨l,x,i,a,b⟩ := e
  exact ⟨Ne.symm l,x,i,b,a⟩

theorem ends (e : adj C A B) : C B ∧ A ≠ B := by
  obtain ⟨l,_,_,_,b⟩ := e
  exact ⟨b.1,l⟩

theorem degree (t : Tight C) (a : C A) (B : SetOf V) : ∃ U, adj C A U ∧ U ≠ B := by
  have choose (T) (v : C T) (n : T ≠ A) : ∃ U, adj C A U ∧ U ≠ T := by
    have ex : ∃ x, T x ∧ ¬A x := by
      apply Classical.byContradiction
      exact fun b => n (t.anti _ _ v a (fun _ j => Classical.byContradiction fun i => b ⟨_,j,i⟩))
    obtain ⟨x,i,j⟩ := ex
    obtain ⟨U,u,e⟩ := mate (x:=x) (A:=A) t ⟨_,v,i⟩ ⟨a,j⟩
    exact ⟨U,⟨Ne.symm e,x,⟨_,v,i⟩,⟨a,j⟩,u⟩,fun h => u.2 (h.symm ▸ i)⟩
  by_cases b : C B ∧ B ≠ A
  · exact choose B b.1 b.2
  obtain ⟨W,R,u,r,z⟩ := HubTruss.pair t.rows
  have ex : ∃ T, C T ∧ T ≠ A := by
    by_cases e : W=A
    · exact ⟨_,r,fun i => z (e.trans i.symm)⟩
    exact ⟨_,u,e⟩
  obtain ⟨T,c,k⟩ := ex
  obtain ⟨U,e,_⟩ := choose _ c k
  exact ⟨_,e,fun i => b (i ▸ And.intro (ends e).1 (Ne.symm e.1))⟩
end FacePairing
