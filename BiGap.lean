import BiTwo

namespace BiBoundary
open DeltaFamily BiLoss ButterflyBlock Cone BlockTools
variable {R C : Type} {G : Mat R C} {x i : R} {y j : C} {k a b : Nat}

theorem area (h : k ≤ a*b) (v : 3 ≤ b) (r : k ≤ 8 ∨ k = 10) :
    k ≤ (a+1)*(b-1) := by
  by_cases f : 4 ≤ a
  · have t := Nat.mul_le_mul (show 5 ≤ a+1 by omega) (show 2 ≤ b-1 by omega)
    omega
  have d : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases d with rfl|rfl|rfl|rfl <;> omega

theorem pairs {P : SetOf R} {Q : SetOf C} (p : Many a P) (q : Many b Q)
    (n : 0 < b) : Many (a*b) (fun z : R × C => P z.1 ∧ Q z.2) := by
  obtain ⟨f,u,d⟩ := p
  obtain ⟨g,v,e⟩ := q
  refine ⟨fun i => (f ⟨i.val / b, (Nat.div_lt_iff_lt_mul n).mpr i.isLt⟩,
    g ⟨i.val % b,Nat.mod_lt _ n⟩),fun _ => ⟨u _,v _⟩,?_⟩
  intro i j t
  have l : i.val / b = j.val / b := congrArg Fin.val (d _ _ (congrArg Prod.fst t))
  have m : i.val % b = j.val % b := congrArg Fin.val (e _ _ (congrArg Prod.snd t))
  exact Fin.ext (by rw [←Nat.mod_add_div i.val b,l,m,Nat.mod_add_div])

def listing (P : SetOf R) (A : List R) := A.Nodup ∧ ∀ u, P u ↔ u ∈ A

theorem count {P : SetOf R} {A : List R} (h : listing P A) : Many A.length P := by
  have f (l : List R) (d : l.Nodup) : Many l.length (fun u => u ∈ l) := by
    induction l with
    | nil => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | cons a l ih =>
      obtain ⟨s,t⟩ := List.nodup_cons.mp d
      exact mono (fun _ m => List.mem_cons.mpr m) (addOne a (ih t) s)
  exact mono (fun u m => (h.2 u).mpr m) (f _ h.1)

theorem boundKey {A : List R} {B : List C}
    (l : listing (BiLoss.flip G y) A) (r : listing (G x) B)
    (w : Many k (fly (add G x y) x y)) : k ≤ A.length * B.length := by
  have h := bound (xs:=A.flatMap (fun i => B.map (Prod.mk i))) w (by
    rintro ⟨i,j⟩ ⟨p,q,s,t,_⟩
    exact List.mem_flatMap.mpr ⟨i,(l.2 i).mp (t.resolve_right (fun e => p e.1.symm)),
      List.mem_map.mpr ⟨j,(r.2 j).mp (s.resolve_right (fun e => q e.2.symm)),rfl⟩⟩)
  simpa only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat] using h

theorem narrow {B : List C} (r : listing (G x) B) (v : B.length ≤ 2)
    (p : G x j) (all : DeltaFamily.sub (G x) (G i))
    (q : Many k (fly G x j)) : atLevel G k i j := by
  apply rectangle (L:=rows G (G x)) (T:=G x) (x:=x) (y:=j)
    (fun _ _ u h => u _ h) (reflSub _) p all p
  apply mono _ q
  rintro ⟨a,b⟩ ⟨n,m,t,u,l⟩
  refine ⟨?_,t,n,m⟩
  intro z h
  by_cases e : z = j
  · exact e.symm ▸ u
  by_cases f : z = b
  · exact f.symm ▸ l
  have big : Many 3 (G x) := three _ |>.mpr ⟨z,j,b,h,p,t,e,f,m⟩
  have aux := bound big (fun w g => (r.2 w).mp g)
  omega

theorem cover {A : List R} {B : List C} (m : ¬G x y)
    (d : ∀ a b, G a y → G x b → G a b)
    (l : listing (BiLoss.flip G y) A) (r : listing (G x) B)
    (sp : spare G x y) (w : k ≤ A.length * B.length) (small : k ≤ 8 ∨ k = 10)
    (p : G x j) (s : i = x ∨ G i y) (q : Many k (fly G x j)) : atLevel G k i j := by
  classical
  have all : DeltaFamily.sub (G x) (G i) :=
    fun b v => s.elim (fun e => e.symm ▸ v) (fun e => d i b e v)
  by_cases t : B.length ≤ 2
  · exact narrow r t p all q
  obtain ⟨z,n,u,g⟩ := sp
  let L := fun a => a = x ∨ a = z ∨ G a y
  have inc : ∀ a b, L a → G x b → G a b := by
    rintro _ _ (rfl|rfl|e) v
    · exact v
    · exact g _ v
    · exact d _ _ e v
  apply rectangle (L:=L) (T:=G x) (x:=x) (y:=j) inc (.inl rfl) p
    (s.imp_right Or.inr) p
  have loc : listing (fun v => v ≠ j ∧ G x v) (B.erase j) := by
    refine ⟨r.1.erase _,fun a => ?_⟩
    simp only [r.1.mem_erase_iff,r.2]
  have a := count loc
  rw [List.length_erase_of_mem ((r.2 j).mp p)] at a
  apply weaken (area w (by omega) small)
  apply mono _ (pairs (addOne z (count l) u) a (by omega))
  rintro ⟨i,b⟩ ⟨h,v,e⟩
  exact ⟨.inr h,e,h.elim (fun t f => n (f.trans t).symm)
    (fun t f => m (f.symm ▸ (show G i y from t))),Ne.symm v⟩

def ends (G : Mat R C) (x : R) (y : C) (k : Nat) :=
  (∀ j, G x j → Many k (fly G x j)) ∧
  (∀ i, G i y → Many k (fly (BiLoss.flip G) y i))

theorem gap {A : List R} {B : List C} (m : ¬G x y)
    (l : listing (BiLoss.flip G y) A) (r : listing (G x) B)
    (h : singleBirth (add G x y) x y) (s : intact G x y) (small : k ≤ 8 ∨ k = 10) :
    gain G x y k ↔ Many k (fly (add G x y) x y) ∧ ¬ends G x y k := by
  rw [one h]
  constructor
  · rintro ⟨w,i,j,⟨p,e,f⟩,n⟩
    have b := (unique (show add G x y x y from .inr ⟨rfl,rfl⟩)).mp h
    have d : ∀ u v, G u y → G x v → G u v := by
      intro u v a c
      exact (b _ _ (.inl a) (.inl c)).resolve_right fun t => m (t.1 ▸ a)
    have size := boundKey l r w
    obtain ⟨a,c⟩ := (backups m).mp s
    refine ⟨w,fun q => n ?_⟩
    rcases f with t|t
    · subst j
      rw [Nat.mul_comm] at size
      exact mirror.mp (cover (G:=BiLoss.flip G) m (fun i j u v => d j i v u)
        r l c size small p (.inl rfl) (q.2 _ p))
    · exact cover m d l r a size small t e (q.1 _ t)
  · rintro ⟨w,n⟩
    refine ⟨w,Classical.byContradiction fun no => n ?_⟩
    have live : ∀ i j, oldPart G x y i j → atLevel G k i j :=
      fun i j t => Classical.byContradiction fun v => no ⟨i,j,t,v⟩
    have raw {U V : Type} {M : Mat U V} {i j} (f : atLevel M k i j) : Many k (fly M i j) :=
      mono (fun _ t => flySub levelGood.1 t) (levelGood.2 _ _ f)
    exact ⟨fun j p => raw (live x j ⟨p,.inl rfl,.inr p⟩),
      fun i p => raw (mirror.mpr (live i y ⟨p,.inr p,.inl rfl⟩))⟩
end BiBoundary
