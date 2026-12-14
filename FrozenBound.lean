import Atoms
import Minima
open Layers Flat Pivot FivePoint MoonBound Locked Mass Tight Minima
open scoped Classical
namespace FrozenBound
variable {V : Type} {A B : Graph V} {D : List V} {G H : Rel V} {x y : V}

theorem lim (a : Simple A) (b : Simple B) (s : Atoms.Le A B) (nd : D.Nodup)
    {P : V → Prop} {k : Nat} (h : cap18 (num D P) ≤ k) :
    Limit A B (fun z => z ∈ D ∧ P z) k := by
  have f := Atoms.unrestricted a b s (D:=inside D P) (nd.sublist List.filter_sublist)
  simp only [Mass.mem] at f
  exact fun L l p => Nat.le_trans (f L l p) h

theorem minus (nd : D.Nodup) (P : V → Prop) (x : V) (m : x ∈ D) (p : P x) :
    num D (fun z => P z ∧ z ≠ x) + 1 = num D P := by
  have i := strict (P:=fun z => P z ∧ z ≠ x) m p (by simp) (fun _ _ q => q.1)
  have j := union (Q:=fun z => P z ∧ z ≠ x) (R:=fun z => z=x) D
    (P:=P) (by intro z _ q; by_cases e : z=x <;> simp [e,q])
  have := solo (P:=fun z => z=x) nd (x:=x) (fun _ _ q => q)
  omega

theorem omitOne (nd : D.Nodup) (m : x ∈ D) : num D (fun z => z ≠ x) + 1 = D.length := by
  simpa only [true_and,fullMass D (P:=fun _ => True) (fun _ _ => trivial)]
    using minus nd (fun _ => True) x m trivial

theorem covered {P Q : V → Prop} (h : ∀ z ∈ D, P z ∨ Q z) :
    num D P + num D Q = num D (fun z => P z ∧ Q z) + D.length := by
  induction D with
  | nil => rfl
  | cons z zs ih =>
    have i := ih (fun w l => h w (List.mem_cons_of_mem _ l))
    have k := h z (by simp)
    by_cases p : P z <;> by_cases q : Q z <;> simp [num,inside,p,q] at i k ⊢ <;> omega

theorem liftLim (a : Simple A) (b : Simple B) (s : Atoms.Le A B) (nd : D.Nodup)
    {U P : V → Prop} {k : Nat} (e : ∀ z, U z ↔ z ∈ D ∧ P z) (h : num D P = k) :
    Limit A B U (cap18 k) := by
  rw [show U = _ from funext (fun z => propext (e z)),← h]
  exact lim a b s nd (Nat.le_refl _)

abbrev Goal (D : List V) (A B : Graph V) :=
  Limit A B (fun z => z ∈ D) (30*g D.length)

theorem large (a : Simple A) (b : Simple B) (s : Atoms.Le A B) (nd : D.Nodup)
    (n : 9 ≤ D.length) (m : x ∈ D) (f : Fixed A B x) (k : 5 ≤ cn D A x) :
    Goal D A B := by
  have l := liftLim a b s nd (U:=skipVertex (fun z => z ∈ D) x)
    (P:=fun z => z ≠ x) (k:=D.length-1) (fun _ => Iff.rfl) (by have := omitOne nd m; omega)
  have r : Limit A B (Away A (fun z => z ∈ D) x) (36*g (D.length-5)) := by
    rw [show Away A (fun z => z ∈ D) x = fun z => z ∈ D ∧ ¬Near A x z by
      funext z; simp [Away,Near,ne_comm]]
    apply lim a b s nd
    have eq : cn D A x + num D (fun z => ¬Near A x z) = D.length := splitLen _ _
    have := up (show num D (fun z => ¬Near A x z) ≤ D.length-5 by omega)
    unfold cap18; split <;> first | omega | split <;> omega
  intro L t p
  have := high a b m f n l r L t p; omega

theorem distant (a : Simple A) (b : Simple B) (s : Atoms.Le A B) (nd : D.Nodup)
    (n : 9 ≤ D.length) (m : x ∈ D) (u : y ∈ D) (f : Fixed A B x) (h : Fixed A B y)
    (i : cn D A x = 4) (j : cn D A y = 4)
    (sep : ∀ z ∈ D, Near A x z → ¬Near A y z) : Goal D A B := by
  have ne : y ≠ x := by rintro rfl; exact sep _ m (.inl rfl) (.inl rfl)
  have e : ¬Near A x y := fun t => sep _ u t (.inl rfl)
  have l : ¬Near A y x := sep _ m (.inl rfl)
  have px : cn D A x + num D (fun z => ¬Near A x z) = D.length := splitLen _ _
  have py : cn D A y + num D (fun z => ¬Near A y z) = D.length := splitLen _ _
  intro L t p
  suffices w : 3*L.length ≤ 5*g D.length by omega
  apply far a b m u ne (fun v => e (.inr v)) f h n _ _ _ _ L t p
  · apply liftLim a b s nd (P:=fun z => z ≠ x ∧ z ≠ y) (by simp [skipVertex,and_assoc])
    have t1 := minus nd (fun z => z ≠ x) y u ne; have := omitOne nd m; dsimp only at *; omega
  · apply liftLim a b s nd (P:=fun z => ¬Near A y z ∧ z ≠ x)
      (by intro z; simp [Away,skipVertex,Near,ne_comm]; grind)
    have := minus nd (fun z => ¬Near A y z) x m l; dsimp only at *; omega
  · apply liftLim a b s nd (P:=fun z => ¬Near A x z ∧ z ≠ y)
      (by intro z; simp [Away,skipVertex,Near,ne_comm,and_assoc])
    have := minus nd (fun z => ¬Near A x z) y u e; dsimp only at *; omega
  · apply liftLim a b s nd (P:=fun z => ¬Near A x z ∧ ¬Near A y z)
      (by intro z; simp [Away,Near,ne_comm,and_assoc])
    have := covered (P:=fun z => ¬Near A x z) (Q:=fun z => ¬Near A y z)
      (D:=D) (fun z v => Classical.or_iff_not_imp_left.mpr (fun w => sep z v (Classical.byContradiction w)))
    dsimp only at *; omega

theorem size (loop : G x x = false) (D : List V) :
    cn D (negG G) x + D.countP (G x) = D.length := by
  have t : (fun z => ¬Near (negG G) x z) = fun z => G x z = true := by
    funext z; by_cases e : x=z
    · subst z; simp [Near,negG,loop]
    simp [Near,negG,e]
  have h : cn D (negG G) x + num D (fun z => ¬Near (negG G) x z) = D.length := splitLen _ _
  rw [t] at h; simpa [num,inside,List.countP_eq_length_filter] using h

def Cluster (D : List V) (A B : Graph V) :=
  (∀ x ∈ D, cn D B x ≤ 4) ∧
  ((∀ x ∈ D, cn D B x ≤ 3) ∨ ∃ x ∈ D, cn D A x = 4 ∧ Fixed A B x) ∧
  ∀ x ∈ D, ∀ y ∈ D, cn D B x = 4 → cn D B y = 4 →
    ∃ z ∈ D, Near B x z ∧ Near B y z

theorem reduce (a : Sym G) (b : Sym H) (sub : Sub G H) (loop : ∀ x, G x x = false ∧ H x x = false)
    (nd : D.Nodup) (all : ∀ x, x ∈ D) (n : 9 ≤ D.length) (fr : Frozen D G H) :
    Goal D (negG H) (negG G) ∨ Cluster D (negG H) (negG G) := by
  have s : Atoms.Le (negG H) (negG G) := fun x y t => ⟨t.1,fun u => t.2 (sub _ _ u)⟩
  have fix (x : V) (e : G x = H x) : Fixed (negG H) (negG G) x := by
    intro z; simp [negG,e]
  obtain ⟨deg,sup⟩ := floors a b sub fr.1 fr.2
  obtain ⟨w,_,minw⟩ := minimum (fun x => D.countP (H x)) (D:=D)
    (by intro e; simp [e] at n)
  let k := D.countP (H w)
  have fl : DegreeFloor D G k := (deg k).mpr fun y => minw y (all y)
  obtain ⟨x,cx,fx⟩ := anchor all sub fl (by intro t; have := t w; unfold k at *; omega)
  have i := size (loop x).2 D
  by_cases small : 5 ≤ cn D (negG H) x
  · exact .inl (large (simpleNeg b) (simpleNeg a) s nd n (all _) (fix _ fx) small)
  have d (y : V) : cn D (negG G) y ≤ cn D (negG H) x := by
    have := fl y; have := size (loop y).1 D; omega
  have low (y : V) (_ : y ∈ D) : cn D (negG G) y ≤ 4 := Nat.le_trans (d y) (by omega)
  by_cases high : ∃ y ∈ D, ∃ z ∈ D, cn D (negG G) y = 4 ∧ cn D (negG G) z = 4 ∧
      ¬∃ u ∈ D, Near (negG G) y u ∧ Near (negG G) z u
  · obtain ⟨y,my,z,mz,l,r,sep⟩ := high
    have t := d y
    have e : G y z = true := by
      apply Classical.byContradiction; intro p; apply sep
      refine ⟨z,mz,?_,.inl rfl⟩
      by_cases u : y=z
      · exact .inl u
      exact .inr ⟨u,p⟩
    have hit : ¬SupportFloor D H (D.length-8+1) := by
      intro v
      have q := sup _ v _ _ e
      have co := covered (D:=D) (P:=fun u => G y u = true) (Q:=fun u => G z u = true)
        (by
          intro u m
          by_cases w : G y u = true
          · exact .inl w
          right; apply Classical.byContradiction; intro h; apply sep
          refine ⟨u,m,?_,?_⟩
          · by_cases p : y=u
            · exact .inl p
            exact .inr ⟨p,w⟩
          by_cases p : z=u
          · exact .inl p
          exact .inr ⟨p,h⟩)
      have a1 := size (loop y).1 D
      have a2 := size (loop z).1 D
      simp [num,inside,← Bool.and_eq_true,← List.countP_eq_length_filter] at co
      unfold U at q
      change D.countP (G y) + D.countP (G z) = D.countP (fun x => G y x && G z x) + D.length at co
      omega
    obtain ⟨u,v,_,fu,fv,du,dv,c⟩ := twoAnchors all sub
      (show DegreeFloor D G (D.length-4) by rw [show D.length-4=k by omega]; exact fl)
      (by omega) hit
    left
    apply distant (simpleNeg b) (simpleNeg a) s nd n (all u) (all v) (fix _ fu) (fix _ fv)
    · have := size (loop u).2 D; omega
    · have := size (loop v).2 D; omega
    intro z _ p q
    rcases c z with h|h
    · exact p.elim (by rintro rfl; simp [(loop _).2] at h) (fun w => w.2 h)
    exact q.elim (by rintro rfl; simp [(loop _).2] at h) (fun w => w.2 h)
  right
  refine ⟨low,?_,fun y my z mz l r => Classical.byContradiction fun h =>
    high ⟨y,my,z,mz,l,r,h⟩⟩
  by_cases p : cn D (negG H) x = 4
  · exact .inr ⟨x,all x,p,fix _ fx⟩
  exact .inl fun y _ => Nat.le_trans (d y) (by omega)

theorem finish (all : ∀ x, x ∈ D) (w : Goal D (negG H) (negG G))
    {L : Family V} (nd : L.Nodup) (ok : ∀ S ∈ L, Change D G H S) :
    3*L.length ≤ 5*g D.length := by
  have eq : (fun z => z ∈ D) = (full : V → Prop) := funext fun z => propext (iff_of_true (all z) trivial)
  have := w L nd (by
    intro S m; rw [eq]; intro h; apply ok S m
    rw [bridge all,bridge all]; exact h.symm)
  omega
#print axioms reduce
#print axioms finish
end FrozenBound
