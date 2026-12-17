import FiberRank
import EditPacking

/- A list of all block codes accounts for every nonsolution maximum,
   irrespective of the order chosen by an enumerator. -/
namespace FiberCount
open FiberRank DeltaFamily
variable {B A V J Q : Type}

def rows (symbols : List A) (f : B → A) [DecidableEq B] : List B → List (B → A)
  | [] => [f]
  | b::t => symbols.flatMap fun z => (rows symbols f t).map
      fun g x => if x = b then z else g x

theorem count [DecidableEq B] (symbols : List A) (f : B → A) (blocks : List B) :
    (rows symbols f blocks).length = symbols.length ^ blocks.length := by
  induction blocks with
  | nil => simp [rows]
  | cons b t ih =>
    rw [rows,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    generalize e : rows symbols f t = R
    rw [e] at ih
    rw [←ih]
    clear ih e
    induction symbols with
    | nil => simp
    | cons z l k =>
      rw [List.flatMap_cons,List.length_append,List.length_map,k,List.length_cons,Nat.succ_mul]
      omega

theorem represent [DecidableEq B] (symbols : List A) (all : ∀ z, z ∈ symbols)
    (f a : B → A) (blocks : List B) :
    ∃ g ∈ rows symbols f blocks, ∀ b ∈ blocks, g b = a b := by
  induction blocks with
  | nil => exact ⟨f,by simp [rows],by simp⟩
  | cons b t ih =>
    obtain ⟨g,h,k⟩ := ih
    refine ⟨fun x => if x = b then a b else g x,?_,?_⟩
    · rw [rows]
      exact List.mem_flatMap.mpr ⟨a b,all _,List.mem_map.mpr ⟨g,h,rfl⟩⟩
    intro x hx
    by_cases e : x = b
    · simp [e]
    exact (if_neg e).trans (k x ((List.mem_cons.mp hx).resolve_left e))

theorem cutoff (P : Model V B J Q) (blocks : List B) (all : ∀ b, b ∈ blocks)
    (symbols : List (J × Q)) (tot : ∀ z, z ∈ symbols) (f : Code B J Q)
    (L : List (SetOf V)) (nd : L.Nodup) (m : ∀ S ∈ L, maximal (face P) S)
    (many : symbols.length ^ blocks.length < L.length) :
    ∃ S ∈ L, solution P S := by
  classical
  apply Classical.byContradiction
  intro h
  apply Nat.not_le_of_lt many
  rw [←count symbols f blocks,← List.length_map (f:=box P)]
  apply EditPacking.size nd
  intro S hs
  obtain ⟨a,e⟩ := ceiling (m S hs) (fun t => h ⟨S,hs,t⟩)
  obtain ⟨g,k,u⟩ := represent symbols tot f a blocks
  have eq : g = a := funext fun b => u b (all b)
  exact List.mem_map.mpr ⟨g,k,by rw [eq,e]⟩

theorem wide {P : Model V B J Q} {S : SetOf V}
    (blocks : List B) (nd : blocks.Nodup)
    (h : passes P S) (L : List V) (u : sub S (RankJoin.pts L)) :
    blocks.length ≤ L.length := by
  rw [←List.length_map (f:=P.block)]
  apply EditPacking.size nd
  intro b _
  obtain ⟨x,a,e⟩ := spans h b
  exact List.mem_map.mpr ⟨x,u x a,e⟩

theorem threshold [Nonempty B] {P : Model V B J Q} {d : Nat}
    (c : collisions P d) (blocks : List B)
    (nd : blocks.Nodup) (k : d+2 < blocks.length) (S : SetOf V) :
    solution P S ↔ SelectorPadding.minimal (dual P) S ∧
      ∀ L : List V, L.length ≤ d+2 → ¬sub S (RankJoin.pts L) := by
  constructor
  · exact fun h => ⟨minimal h,fun L b u => Nat.not_le_of_lt k
      (Nat.le_trans (wide blocks nd h.2 L u) b)⟩
  exact fun h => large c h.1 h.2
end FiberCount
