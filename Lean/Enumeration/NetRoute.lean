import NetDelta
import LinkWalk

/- Compare two hereditary families without listing the old family. The
   search in a region Y includes a mandatory obstruction minus one vertex.
   The local maximal sets C are either recovered from a reported completion,
   or from one local move at an opposite direct change. -/
namespace NetRoute
open DeltaFamily PrefixEnum NetDelta LinkWalk
variable {V : Type} {P Q : Family V} {Y C R S T U A E : SetOf V}
  {x : V} {D : List V}

def region (P Q : Family V) (x : V) (E Y : SetOf V) :=
  ¬P (put E x) ∧ ∀ B, sub E B → sub B Y → Q B → Q (put B x)

theorem covers (m : maximal P S) (s : sub S Y) : inside P Y S :=
  ⟨⟨m.1,s⟩,fun _ p => m.2 _ p.1⟩

theorem indirect (q : hereditary Q) (l : change P Q S) (h : Q S) :
    ∃ x, ¬S x ∧ Q (put S x) := by
  apply Classical.byContradiction
  intro n
  apply l.2
  refine ⟨h,fun T b a x t => Classical.byContradiction fun z => ?_⟩
  exact n ⟨x,z,q _ T (fun y u => u.elim (a y) (fun e => e.symm ▸ t)) b⟩

theorem recover (p : hereditary P) (m : inside P Y C) (u : P U) (c : sub C U) :
    C = meet U Y :=
  antisym (fun z t => ⟨c z t,m.1.2 z t⟩)
    (m.2 _ ⟨p _ U (fun _ h => h.1) u,fun _ h => h.2⟩
      (fun z t => ⟨c z t,m.1.2 z t⟩))

theorem one (p : hereditary P) (m : inside P Y C) (n : inside P Y R)
    (u : P U) (a : sub C U) (b : sub R U) : C = R :=
  (recover p m u a).trans (recover p n u b).symm

def ticket (P Q : Family V) (Y C : SetOf V) :=
  ∃ T x A, direct Q P T ∧ localNode Q T x A ∧ C = meet A Y

/-- Never drop C while walking towards U. At the first P-feasible
    completion, the previous Q maximum and one local list recover C. -/
theorem cross (p : hereditary P) (q : hereditary Q) (all : ∀ v, v ∈ D)
    (m : inside P Y C) (s : direct Q P S) (c : sub C S)
    (target : maximal Q U) (a : P U) (b : sub C U) : ticket P Q Y C := by
  have go : ∀ L : List V, ticket P Q Y C ∨
      ∃ T, direct Q P T ∧ sub C T ∧ ∀ v ∈ L, U v → T v := by
    intro L
    induction L with
    | nil => exact .inr ⟨_,s,c,by simp⟩
    | cons x L ih =>
      rcases ih with done|⟨T,h,t,g⟩
      · exact .inl done
      by_cases r : U x → T x
      · exact .inr ⟨_,h,t,fun v z => (List.mem_cons.mp z).elim
          (fun e => e.symm ▸ r) (g v)⟩
      have u : U x := Classical.byContradiction fun y => r (fun k => (y k).elim)
      obtain ⟨W,step,mw,keep⟩ := advance q all target.1 u (S:=T) (fun v => r (fun _ => v))
      have cw : sub C W := fun v z => keep v (.inl ⟨t v z,b v z⟩)
      by_cases w : P W
      · obtain ⟨y,A,_,_,l,eq⟩ := step
        have subA : sub A W := eq.symm ▸ (closure q D l.1.1).2.1
        refine .inl ⟨T,y,A,h,l,recover p m (p A W subA w) ?_⟩
        rw [←trace q l mw.1 subA]
        exact fun v z => ⟨cw v z,.inl (t v z)⟩
      refine .inr ⟨W,⟨mw,w⟩,cw,?_⟩
      intro v i z
      exact keep v ((List.mem_cons.mp i).symm.imp_left fun f => ⟨g v f z,z⟩)
  rcases go D with done|⟨T,h,_,g⟩
  · exact done
  have eq := antisym (fun v => g v (all v)) (target.2 T h.1.1 (fun v => g v (all v)))
  exact (h.2 (eq ▸ a)).elim

theorem charge (p : hereditary P) (q : hereditary Q) (all : ∀ v, v ∈ D)
    (r : region P Q x E Y) (seed : sub E C) (m : inside P Y C)
    (u : maximal P U) (b : sub C U) :
    (change P Q U ∧ C = meet U Y) ∨ ticket P Q Y C := by
  by_cases h : maximal Q U
  · have f := r.2 _ seed m.1.2 (q _ _ b h.1)
    obtain ⟨t,i⟩ := NetDelta.complete q all f
    have n : ¬P (greedy Q D (put C x)) := fun z =>
      r.1 (p _ _ (comp (fun _ y => y.imp_left (seed _)) i) z)
    exact .inr (cross p q all m ⟨t,n⟩ (fun _ z => i _ (.inl z)) h u.1 b)
  exact .inl ⟨⟨u,h⟩,recover p m u.1 b⟩

/-- A prefix may contain unfinished searches. The two supplied lists need
    only contain outputs already accounted for, not every final solution. -/
def pool (Y : SetOf V) (D : List V) (gen : Generator V)
    (reported opposite : List (SetOf V)) :=
  (reported.map (fun a => meet a Y)) ++
    opposite.flatMap fun t => D.flatMap fun z => (gen t z).map (fun a => meet a Y)

theorem fit {B : Type} {L M : List B} (h : L.Nodup) (a : L ⊆ M) :
    L.length ≤ M.length := by
  classical
  induction L generalizing M with
  | nil => simp
  | cons x L ih =>
    obtain ⟨n,r⟩ := List.nodup_cons.mp h
    have k : x ∈ M := a (by simp)
    have le := ih (M:=M.erase x) r (fun {y} m => (List.mem_erase_of_ne
      (show y ≠ x from fun e => n (e ▸ m))).mpr (a (List.mem_cons_of_mem _ m)))
    rw [List.length_erase_of_mem k] at le
    have := List.length_pos_of_mem k
    simp only [List.length_cons]
    omega

theorem flat {B W : Type} {L : List B} {f : B → List W} {b : Nat}
    (a : ∀ x ∈ L, (f x).length ≤ b) : (L.flatMap f).length ≤ L.length*b := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun y m => a y (List.mem_cons_of_mem _ m))) (a x (by simp))

theorem budget {gen : Generator V} {candidates reported opposite : List (SetOf V)}
    {b : Nat} (p : hereditary P) (q : hereditary Q) (all : ∀ v, v ∈ D)
    (r : region P Q x E Y) (valid : Valid Q gen)
    (cost : ∀ T ∈ opposite, ∀ z ∈ D, (gen T z).length ≤ b)
    (ready : ∀ T, direct Q P T → T ∈ opposite)
    (nodup : candidates.Nodup)
    (tick : ∀ C ∈ candidates, sub E C ∧ inside P Y C ∧
      ∃ U, maximal P U ∧ sub C U ∧ (change P Q U → U ∈ reported)) :
    candidates.length ≤ reported.length + opposite.length * (D.length * b) := by
  have cover : candidates ⊆ pool Y D gen reported opposite := by
    intro C a
    obtain ⟨s,m,U,u,h,f⟩ := tick C a
    rcases charge p q all r s m u h with ⟨l,e⟩|⟨T,z,R,d,w,e⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,f l,e.symm⟩)
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨T,ready T d,
      List.mem_flatMap.mpr ⟨z,all z,List.mem_map.mpr
        ⟨R,((valid T d.1.1 z).2 R).mpr w,e.symm⟩⟩⟩)
  apply Nat.le_trans (fit nodup cover)
  rw [pool,List.length_append,List.length_map]
  exact Nat.add_le_add_left (flat fun T t => flat fun z n =>
    by rw [List.length_map]; exact cost T t z n) _
end NetRoute
