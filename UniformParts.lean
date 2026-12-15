import RankLift
import UniformSeal

/- A complete multipartite r-graph has all rainbow r-sets as edges.
   Faces smaller than r are still cliques, even with repeated colours. -/
namespace UniformParts
open DeltaFamily Cone BlockTools UniformChange
variable {V C : Type} {p : V → C} {S T E : SetOf V} {x y : V} {r : Nat}

def rainbow (p : V → C) (S : SetOf V) :=
  ∀ x y, S x → S y → p x = p y → x = y
def full (p : V → C) (S : SetOf V) := ∀ y, ∃ x, S x ∧ p x = p y
def alone (p : V → C) (x : V) := ∀ y, p y = p x → y = x

theorem pick (h : Many r S) : ∃ T, size r T ∧ sub T S := by
  induction r generalizing S with
  | zero =>
    refine ⟨fun _ => False,⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,?_⟩,
      fun _ a => a.elim⟩
    rintro ⟨_,a,_⟩
    exact a 0
  | succ r ih =>
    have hh := h
    obtain ⟨f,u,_⟩ := hh
    obtain ⟨T,a,b⟩ := ih (remove h (f 0))
    exact ⟨_,RankLift.insertSize a (fun q => (b _ q).2 rfl),
      fun z q => q.elim (fun v => (b _ v).1) (fun e => e.symm ▸ u 0)⟩

theorem feasible (a : rainbow p S) : clique r (rainbow p) S :=
  fun _ _ t x y u v => a x y (t _ u) (t _ v)

theorem decode (h : Many (r+2) S) (a : clique (r+2) (rainbow p) S) :
    rainbow p S := by
  intro x y l m e
  apply Classical.byContradiction
  intro n
  obtain ⟨T,t,s⟩ := pick (remove (remove h x) y)
  have b := RankLift.insertSize t (x:=y) (fun q => (s _ q).2 rfl)
  have d := RankLift.insertSize b (x:=x) (fun q => q.elim (fun u => (s _ u).1.2 rfl) n)
  have w : sub (put (put T y) x) S := by
    rintro z ((u|rfl)|rfl)
    · exact (s _ u).1.1
    · exact m
    · exact l
  exact n (a _ d w x y (.inr rfl) (.inl (.inr rfl)) e)

theorem append (a : rainbow p S) (n : ∀ y, S y → p y ≠ p x) :
    rainbow p (put S x) := by
  rintro y z (u|rfl) (v|rfl) e
  · exact a _ _ u v e
  · exact (n _ u e).elim
  · exact (n _ v e.symm).elim
  · rfl

theorem births (h : Many (r+2) E) :
    birth (clique (r+2) (rainbow p)) E S ↔ sub E S ∧ rainbow p S ∧ full p S := by
  rw [birthIff]
  constructor
  · rintro ⟨⟨q,t⟩,d⟩
    have a := decode (mono d h) q
    refine ⟨d,a,fun y => Classical.byContradiction fun n => ?_⟩
    have b := append (x:=y) a (fun x u e => n ⟨x,u,e⟩)
    exact n ⟨y,t _ (feasible b) (fun _ u => .inl u) _ (.inr rfl),rfl⟩
  · rintro ⟨d,a,f⟩
    refine ⟨⟨feasible a,?_⟩,d⟩
    intro T q t z u
    obtain ⟨x,v,e⟩ := f z
    exact decode (mono (comp d t) h) q x z (t _ v) u e ▸ v

theorem losses (h : Many (r+2) E) (outside : ¬ full p E) :
    loss (clique (r+2) (rainbow p)) E T ↔
      ∃ S x, birth (clique (r+2) (rainbow p)) E S ∧ E x ∧ alone p x ∧ T = drop S x := by
  rw [lossIff (UniformSeal.her _ _)]
  constructor
  · rintro ⟨a,S,x,b,m,rfl⟩
    obtain ⟨d,q,_⟩ := (births h).mp b
    refine ⟨S,x,b,m,?_,rfl⟩
    intro y e
    apply Classical.byContradiction
    intro n
    have f := append (S:=drop S x) (x:=y)
      (fun i j u v => q i j u.1 v.1)
      (fun i u w => u.2 (q i x u.1 (d x m) (w.trans e)))
    have g : ¬sub E (put (drop S x) y) :=
      fun t => (t x m).elim (fun z => z.2 rfl) (fun z => n z.symm)
    have v := a.2 _ ⟨feasible f,g⟩ (fun _ u => .inl u) y (.inr rfl)
    exact n (q y x v.1 (d x m) e)
  · rintro ⟨S,x,b,m,l,rfl⟩
    obtain ⟨d,q,f⟩ := (births h).mp b
    have more : ∃ z, S z ∧ ¬ E z := by
      apply Classical.byContradiction
      intro no
      apply outside
      intro y
      obtain ⟨z,v,e⟩ := f y
      exact ⟨z,Classical.byContradiction fun n => no ⟨z,v,n⟩,e⟩
    obtain ⟨z,v,n⟩ := more
    have w := remove (mono (fun i u => u.elim (fun e => e.symm ▸ v) (d i)) (addOne z h n)) x
    refine ⟨⟨⟨feasible (fun i j u t => q i j u.1 t.1),fun t => (t x m).2 rfl⟩,?_⟩,S,x,b,m,rfl⟩
    intro U a t y u
    have ne : y ≠ x := by
      rintro rfl
      exact a.2 (fun i j => by
        by_cases e : i = y
        · exact e.symm ▸ u
        · exact t _ ⟨d _ j,e⟩)
    obtain ⟨i,j,e⟩ := f y
    have i' : i ≠ x := fun g => ne (l y (e.symm.trans (congrArg p g)))
    exact ⟨decode (mono t w) a.1 i y (t _ ⟨j,i'⟩) u e ▸ j,ne⟩
end UniformParts
