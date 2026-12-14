import Flat
import SignCover
namespace SignCover
open Layers Flat
variable {V : Type} {G s : Rel V} {S : V → Prop} {f : V → Bool}
def Included {X : Type} (P Q : X → Prop) := ∀ x, P x → Q x
def Extremal {X : Type} (P : (X → Prop) → Prop) (S : X → Prop) :=
  P S ∧ ∀ T, P T → Included S T → Included T S
def BalancedClique (G s : Rel V) (S : V → Prop) :=
  IsClique G S ∧ ∃ f, Consistent s S f
def base (Y : V × Bool → Prop) (x : V) := ∃ i, Y (x,i)

theorem taggedClique (g : IsClique G S) (a : Consistent s S f) :
    IsClique (cover s G) (Tagged S f) := by
  rintro ⟨x,i⟩ ⟨sx,ex⟩ ⟨y,j⟩ ⟨sy,ey⟩ ne
  change i = f x at ex
  change j = f y at ey
  have n : x ≠ y := by
    rintro rfl
    exact ne (Prod.ext rfl (ex.trans ey.symm))
  exact Bool.and_eq_true_iff.mpr ⟨g x sx y sy n, beq_iff_eq.mpr
    (show j = (i ^^ s x y) from by rw [ey,ex,a x sx y sy n])⟩

theorem single {Y : V × Bool → Prop} (loop : ∀ x, G x x = false)
    (c : IsClique (cover s G) Y) {x : V} {i j : Bool}
    (p : Y (x,i)) (q : Y (x,j)) : i = j := by
  apply Classical.byContradiction; intro ne
  have a := c (x,i) p (x,j) q (fun e => ne (congrArg Prod.snd e))
  simp [cover,loop] at a

theorem readBack {Y : V × Bool → Prop} (loop : ∀ x, G x x = false)
    (c : IsClique (cover s G) Y) :
    BalancedClique G s (base Y) ∧ ∃ f, Y = Tagged (base Y) f := by
  classical
  let f := fun x => decide (Y (x,true))
  have sat : ∀ x, base Y x → Y (x,f x) := by
    rintro x ⟨i,m⟩
    by_cases h : Y (x,true)
    · simp [f,h]
    · cases i
      · simpa [f,h] using m
      · exact (h m).elim
  have read : ∀ x, base Y x → ∀ y, base Y y → x ≠ y →
      G x y = true ∧ f y = (f x ^^ s x y) := by
    intro x a y b ne
    have p := c _ (sat x a) _ (sat y b) (fun e => ne (congrArg Prod.fst e))
    exact ⟨(Bool.and_eq_true_iff.mp p).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp p).2⟩
  refine ⟨⟨fun x a y b ne => (read x a y b ne).1,
    f,fun x a y b ne => (read x a y b ne).2⟩,f,?_⟩
  funext ⟨x,i⟩; apply propext
  constructor
  · intro m
    exact ⟨⟨i,m⟩,single loop c m (sat x ⟨i,m⟩)⟩
  · rintro ⟨a,e⟩
    change i = f x at e
    rw [e]; exact sat _ a

theorem signedMax (loop : ∀ x, G x x = false) {x : V} (root : S x)
    (a : Consistent s S f) :
    Extremal (IsClique (cover s G)) (Tagged S f) ↔
      Extremal (BalancedClique G s) S := by
  constructor
  · rintro ⟨c,maxi⟩
    have proj : base (Tagged S f) = S := by
      funext y; apply propext
      exact ⟨fun ⟨_,p⟩ => p.1,fun m => ⟨f y,m,rfl⟩⟩
    refine ⟨proj ▸ (readBack loop c).1,?_⟩
    rintro T ⟨cl,b,h⟩ sub
    have matchRoot : ∃ p, Consistent s T p ∧ f x = p x := by
      by_cases e : f x = b x
      · exact ⟨b,h,e⟩
      · refine ⟨_,switchTag h,?_⟩
        change f x = !(b x)
        cases u : f x <;> cases v : b x <;> simp [u,v] at e ⊢
    obtain ⟨p,hp,e⟩ := matchRoot
    have onS : Consistent s S p :=
      fun u i v j k => hp u (sub u i) v (sub v j) k
    have subtag : Included (Tagged S f) (Tagged T p) := by
      rw [uniqueTag a onS root e]
      exact fun z m => ⟨sub _ m.1,m.2⟩
    intro y m
    exact (maxi _ (taggedClique cl hp) subtag (y,p y) ⟨m,rfl⟩).1
  · rintro ⟨⟨cl,_⟩,maxi⟩
    refine ⟨taggedClique cl a,?_⟩
    intro Y c sub
    have eq := maxi _ (readBack loop c).1 (fun z m => ⟨f z,sub (z,f z) ⟨m,rfl⟩⟩)
    rintro ⟨y,i⟩ m
    have sy := eq y ⟨i,m⟩
    exact ⟨sy,single loop c m (sub (y,f y) ⟨sy,rfl⟩)⟩
#print axioms readBack
#print axioms signedMax
end SignCover
