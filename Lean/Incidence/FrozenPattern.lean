import FrozenDense

/- Patterns use the numbering of FrozenDense.cross. Vertices 9 and 10
   model arbitrary distinct universal vertices used as endpoints. -/
namespace FrozenPattern

abbrev I := Fin 11
structure Square where
  a : I
  b : I
  c : I
  d : I
  rest : List I

def edge (x y : I) : Bool :=
  if h : x.val < 9 then !(FrozenDense.cross ⟨x.val,h⟩).any (fun i => i.val == y.val)
  else x != y

def points (s : Square) := s.a :: s.b :: s.c :: s.d :: s.rest

def check (x y : I) (s : Square) : Bool :=
  s.rest.length == (if x.val < 9 then 0 else 1) + (if y.val < 9 then 0 else 1) &&
  (points s).all (fun i => i.val < 9 && edge x i && edge y i) &&
  s.a != s.b && s.c != s.d && edge s.a s.c && edge s.a s.d &&
  edge s.b s.c && edge s.b s.d &&
  s.rest.all (fun i => edge i s.a && edge i s.b && edge i s.c && edge i s.d) &&
  s.rest.all (fun i => s.rest.all (fun j => i == j || edge i j)) &&
  decide s.rest.Nodup

def shapes : List Square := [
  ⟨0,1,2,3,[]⟩, ⟨0,1,2,3,[5]⟩, ⟨0,1,2,3,[6]⟩,
  ⟨0,1,4,5,[6]⟩, ⟨0,1,5,7,[]⟩, ⟨0,1,6,8,[]⟩,
  ⟨2,3,4,5,[6]⟩, ⟨2,3,5,7,[]⟩, ⟨2,3,6,8,[]⟩,
  ⟨5,7,6,8,[]⟩, ⟨0,1,5,6,[]⟩, ⟨2,3,5,6,[]⟩, ⟨0,1,2,3,[4,5]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem valid : ∀ x y : I, edge x y = true → shapes.any (check x y) = true := by
  decide +kernel

theorem square (x y : I) (e : edge x y = true) :
    ∃ s, check x y s = true := by
  obtain ⟨s,_,h⟩ := List.any_eq_true.mp (valid x y e)
  exact ⟨s,h⟩

theorem tight : ∀ i : Fin 9, (edge 7 ⟨i.val,by omega⟩ && edge 8 ⟨i.val,by omega⟩) =
    decide (i.val < 4) := by decide

end FrozenPattern
