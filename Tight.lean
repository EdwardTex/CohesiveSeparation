import CoreTruss
import EdgeBudget
open Layers Flat CoreTruss MoonBound
namespace Tight
variable {V : Type}
def pair (x y u v : V) := u=x ∧ v=y ∨ u=y ∧ v=x
def Two (G H : Rel V) := ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
  G x y = false ∧ G x z = false ∧ ∀ u v, H u v = true ↔
    G u v = true ∨ pair x y u v ∨ pair x z u v

def Change (D : List V) (G H : Rel V) (S : V → Prop) :=
  ¬ (MaxOn G D S ↔ MaxOn H D S)

structure Pack (D : List V) (G H : Rel V) (L : List (V → Prop)) : Prop where
  nd : D.Nodup
  all : ∀ x, x ∈ D
  valid : ∀ F, F=G ∨ F=H → Sym F ∧ ∀ x, F x x = false
  two : Two G H
  noRep : L.Nodup
  ok : ∀ S ∈ L, Change D G H S

def Dense (D : List V) (G : Rel V) (r : Nat) :=
  ∀ x, D.length ≤ r + D.countP (G x)

def pre (d : Nat) (G : Rel V) : Rel (Fin d ⊕ V)
  | .inl _, .inl _ => false
  | .inr i, .inr j => G i j
  | _, _ => true

def onTop (d : Nat) (D : List V) : List (Fin d ⊕ V) :=
  (List.finRange d).map Sum.inl ++ D.map Sum.inr

def tag {d : Nat} (i : Fin d) (S : V → Prop) : Fin d ⊕ V → Prop
  | .inl j => j=i
  | .inr v => S v

def records (d : Nat) (L : List (V → Prop)) :=
  (List.finRange d).flatMap fun i => L.map (tag i)
theorem len (d : Nat) (L : List (V → Prop)) : (records d L).length = d*L.length := by
  unfold records
  conv => rhs; lhs; rw [← List.length_finRange (n:=d)]
  generalize List.finRange d = xs
  induction xs with
  | nil => simp
  | cons i l ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem tagIff {d : Nat} (i : Fin d) (S : V → Prop) (D : List V)
    (all : ∀ x, x ∈ D) (G : Rel V) :
    MaxOn (pre d G) (onTop d D) (tag i S) ↔ MaxOn G D S := by
  constructor
  · rintro ⟨c,_,m⟩
    refine ⟨fun x a y b n => c (.inr x) a (.inr y) b (by simpa using n),fun x _ => all x,?_⟩
    intro x h p
    apply m (.inr x) (by simp [onTop,h])
    rintro (j|y) q n
    · rfl
    exact p y q (fun e => n (congrArg _ e))
  · rintro ⟨c,_,m⟩
    refine ⟨?_,?_,?_⟩
    · rintro (j|x) p (k|y) q n
      · change j=i at p
        change k=i at q
        simp [p,q] at n
      · rfl
      · rfl
      exact c x p y q (fun e => n (congrArg _ e))
    · rintro (j|x) _ <;> simp [onTop,memFin,all]
    · rintro (j|x) _ p
      · change j=i
        apply Classical.byContradiction; intro ne
        exact Bool.false_ne_true (p (.inl i) rfl (by simpa using ne))
      · exact m x (all x) (fun y q n => p (.inr y) q (by simpa using n))

theorem symPre {G : Rel V} (d : Nat) (s : Sym G) : Sym (pre d G) := by
  rintro (i|i) (j|j) <;> first | rfl | exact s _ _

theorem Pack.add {D : List V} {G H : Rel V} {L : List (V → Prop)}
    (p : Pack D G H L) (d : Nat) :
    Pack (onTop d D) (pre d G) (pre d H) (records d L) := by
  constructor
  · rw [onTop,List.Nodup,List.pairwise_append]
    refine ⟨ndMap (ndFin _) _ (by simp),ndMap p.nd _ (by simp),?_⟩
    intro a u b v eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
    contradiction
  · rintro (i|i) <;> simp [onTop,memFin,p.all]
  · have good (F) (h : F=G ∨ F=H) : Sym (pre d F) ∧ ∀ x, pre d F x x = false :=
      ⟨symPre d (p.valid F h).1,by rintro (x|x); rfl; exact (p.valid F h).2 x⟩
    rintro F (rfl|rfl)
    · exact good _ (.inl rfl)
    exact good _ (.inr rfl)
  · obtain ⟨x,y,z,a,b,c,e,f,h⟩ := p.two
    refine ⟨.inr x,.inr y,.inr z,by simp [a],by simp [b],by simp [c],e,f,?_⟩
    rintro (i|i) (j|j) <;> simp [pre,pair]
    exact h i j
  · rw [records,List.Nodup,List.pairwise_flatMap]
    refine ⟨fun i _ => ndMap p.noRep _ (fun S T e => funext fun x => congrFun e (.inr x)),?_⟩
    apply List.Pairwise.imp _ (ndFin d)
    intro i j ne x a y b eq
    obtain ⟨S,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨T,_,rfl⟩ := List.mem_map.mp b
    exact ne (show tag j T (.inl i) from eq ▸ (show tag i S (.inl i) from rfl))
  · intro R m
    obtain ⟨i,_,r⟩ := List.mem_flatMap.mp m
    obtain ⟨S,h,rfl⟩ := List.mem_map.mp r
    unfold Change
    rw [tagIff _ _ _ p.all, tagIff _ _ _ p.all]
    exact p.ok S h

theorem densePre {D : List V} {G : Rel V} {r : Nat}
    (p : Dense D G r) (d : Nat) (le : d ≤ r) :
    Dense (onTop d D) (pre d G) r := by
  rintro (x|x) <;> simp [onTop,List.countP_append,List.countP_map,Function.comp_def,pre]
  · omega
  have u : D.length ≤ r + D.countP (fun y => G x y) := p x; omega

def small (s : Bool) (x y : Fin 3) := s && (x != y) && (x==0 || y==0)
def base : List (Fin 3 → Prop) :=
  [fun i => i=0,fun i => i=1,fun i => i=2,fun i => i=0 ∨ i=1,fun i => i=0 ∨ i=2]
theorem emptyFin {p : Fin 0 → Prop} : (∀ i, p i) ↔ True := ⟨fun _ => trivial,fun _ i => i.elim0⟩
theorem seed : Pack (List.finRange 3) (small false) (small true) base := by
  refine ⟨ndFin _,memFin,?_,?_,?_,?_⟩
  · rintro F (rfl|rfl) <;> simp [Sym,small,bne_comm,Bool.or_comm]
  · refine ⟨0,1,2,by decide,by decide,by decide,rfl,rfl,?_⟩
    simp [pair,Fin.forall_fin_succ,emptyFin,small]
  · simp [base,funext_iff,Fin.forall_fin_succ,emptyFin]
  · simp [base,Change,MaxOn,IsClique,memFin,Fin.forall_fin_succ,emptyFin,small]

theorem blocks {D : List V} {G : Rel V} {a : Nat}
    (all : ∀ x, x ∈ D) (s : Sym G) (w : Dense D G 3) (h : 3 ≤ a) :
    Blocks (pre a (pre 3 G))
      ((List.finRange a).map Sum.inl)
      ((List.finRange 3).map (fun i => Sum.inr (Sum.inl i)))
      (D.map (fun x => Sum.inr (Sum.inr x))) := by
  refine ⟨symPre a (symPre 3 s),?_,?_,?_,?_,?_,?_,by simpa,?_⟩
  · rintro (x|x|x) <;> simp [memFin,all]
  all_goals
    intro x m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    first
    | intro y n
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp n
      rfl
    | simp [List.countP_map,pre,Function.comp_def]; exact w i

theorem frozen {D : List V} {G H : Rel V} {L : List (V → Prop)}
    (p : Pack D G H L) (a : Nat) (ha : 3 ≤ a) (d : Dense D G 3) (f : Dense D H 3) :
    let E := onTop a (onTop 3 D)
    let I := pre a (pre 3 G)
    let J := pre a (pre 3 H)
    (∀ k x, Member E I k x ↔ Member E J k x) ∧
    (∀ t x y, I x y = true → (InUnd E t I x y ↔ InUnd E t J x y)) := by
  have u := blocks p.all (p.valid G (.inl rfl)).1 d ha
  have v := blocks p.all (p.valid H (.inr rfl)).1 f ha
  have sub : Sub (pre a (pre 3 G)) (pre a (pre 3 H)) := by
    obtain ⟨_,_,_,_,_,_,_,_,q⟩ := ((p.add 3).add a).two
    exact fun x y b => (q x y).mpr (.inl b)
  dsimp only
  simp only [onTop,List.map_append,List.map_map,Function.comp_def,← List.append_assoc]
  constructor
  · intro k x
    exact (coreFlat u k x).trans (coreFlat v k x).symm
  intro t x y h
  apply (trussFlat u t x y).trans
  apply Iff.trans _ (trussFlat v t x y).symm
  simp only [sub x y h,h]

def Tail (n : Nat) := ∃ (V : Type) (D : List V) (G H : Rel V) (L : List (V → Prop)) (a : Nat),
  Pack D G H L ∧ Dense D G 3 ∧ Dense D H 3 ∧ 3 ≤ a ∧
    a+3+D.length = n ∧ a*(3*L.length) = 5*g (n-3)

theorem tails (n : Nat) (h : 9 ≤ n) : Tail n := by
  have ds (s : Bool) : Dense (List.finRange 3) (small s) 3 := by
    intro i; rw [List.length_finRange]; omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    match m with
    | 0 => exact ⟨_,_,_,_,_,3,seed,ds _,ds _,by decide,by simp,by decide⟩
    | 1 => exact ⟨_,_,_,_,_,4,seed,ds _,ds _,by decide,by simp,by decide⟩
    | 2 => exact ⟨_,_,_,_,_,3,seed.add 2,densePre (ds _) 2 (by decide),
        densePre (ds _) 2 (by decide),by decide,by simp [onTop],by decide⟩
    | k+3 =>
      obtain ⟨W,D,I,J,L,a,p,d,f,b,e,t⟩ := ih (9+k) (by omega) (by omega)
      refine ⟨_,_,_,_,_,a,p.add 3,densePre d _ (by decide),densePre f _ (by decide),b,?_,?_⟩
      · simp [onTop]; omega
      rw [len, Nat.mul_left_comm a 3,t,show 9+(k+3)-3=9+k-3+3 by omega,
          plus _ (by omega)]; omega

def Frozen (D : List V) (G H : Rel V) :=
    (∀ k x, Member D G k x ↔ Member D H k x) ∧
    (∀ t x y, G x y = true → (InUnd D t G x y ↔ InUnd D t H x y))

theorem lower (n : Nat) (h : 9 ≤ n) :
    ∃ (V : Type) (D : List V) (G H : Rel V) (L : List (V → Prop)),
      D.length = n ∧ Pack D G H L ∧ Frozen D G H ∧ L.length = 5*g (n-3) := by
  obtain ⟨W,D,I,J,L,a,p,d,f,b,e,t⟩ := tails n h
  exact ⟨_,_,_,_,_,by simp [onTop]; omega,(p.add 3).add a,frozen p a b d f,by rw [len,len,t]⟩

#print axioms lower
end Tight
