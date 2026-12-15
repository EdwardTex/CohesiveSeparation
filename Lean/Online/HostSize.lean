import OnlineHosts

/- An explicit list cover is an upper bound, even with repetitions or
   unused slots. No cost for constructing this enumeration is asserted. -/
namespace HostSize
open SilentCore ButterflyBlock
variable {X Y R C : Type} {n m k : Nat} {P : X → Prop} {Q : Y → Prop}

def Cover (P : X → Prop) (n : Nat) :=
  ∃ xs : List X, xs.length ≤ n ∧ ∀ x, P x → x ∈ xs
abbrev Size (X : Type) (n : Nat) := Cover (fun _ : X => True) n
abbrev Edges (A : Mat R C) (n : Nat) := Cover (fun e : R × C => A e.1 e.2) n

theorem up (p : Cover P n) (h : n ≤ m) : Cover P m := by
  obtain ⟨xs,l,t⟩ := p
  exact ⟨xs,Nat.le_trans l h,t⟩

theorem narrow {Q : X → Prop} (p : Cover P n) (h : ∀ x, Q x → P x) : Cover Q n := by
  obtain ⟨xs,l,t⟩ := p
  exact ⟨xs,l,fun x a => t x (h x a)⟩

theorem image (p : Cover P n) (f : X → Y)
    (h : ∀ y, Q y → ∃ x, P x ∧ f x = y) : Cover Q n := by
  obtain ⟨xs,l,t⟩ := p
  refine ⟨xs.map f,by simpa using l,fun y a => ?_⟩
  obtain ⟨x,b,rfl⟩ := h y a
  exact List.mem_map.mpr ⟨x,t _ b,rfl⟩

theorem tagged (p : Cover P n) : Size (Subtype P) n := by
  classical
  obtain ⟨xs,l,t⟩ := p
  let f := fun x => if h : P x then some (⟨x,h⟩ : Subtype P) else none
  refine ⟨xs.filterMap f,Nat.le_trans (List.length_filterMap_le _ _) l,?_⟩
  rintro ⟨x,a⟩ _
  exact List.mem_filterMap.mpr ⟨x,t _ a,by simp [f,a]⟩

theorem join {A B T : X → Prop} (a : Cover A n) (b : Cover B m)
    (h : ∀ x, T x → A x ∨ B x) : Cover T (n+m) := by
  obtain ⟨xs,l,t⟩ := a
  obtain ⟨ys,r,u⟩ := b
  exact ⟨xs++ys,by simp; omega,fun x p => List.mem_append.mpr ((h x p).imp (t x) (u x))⟩

theorem pair (a : Cover P n) (b : Cover Q m) :
    Cover (fun e : X × Y => P e.1 ∧ Q e.2) (n*m) := by
  obtain ⟨xs,l,t⟩ := a
  obtain ⟨ys,r,u⟩ := b
  refine ⟨xs.flatMap (fun x => ys.map (fun y => (x,y))),?_,?_⟩
  · simpa [List.length_flatMap,List.map_const',List.sum_replicate_nat] using Nat.mul_le_mul l r
  · rintro ⟨x,y⟩ ⟨p,q⟩
    exact List.mem_flatMap.mpr ⟨x,t x p,List.mem_map.mpr ⟨y,u y q,rfl⟩⟩

theorem prod (a : Size X n) (b : Size Y m) : Size (X × Y) (n*m) :=
  narrow (pair a b) (fun _ _ => ⟨trivial,trivial⟩)

theorem plus (a : Size X n) (b : Size Y m) : Size (Sum X Y) (n+m) := by
  obtain ⟨xs,l,t⟩ := a
  obtain ⟨ys,r,u⟩ := b
  refine ⟨xs.map Sum.inl ++ ys.map Sum.inr,by simp; omega,?_⟩
  rintro (x|y) _ <;> simp [t,u]

theorem opt (a : Size X n) : Size (Option X) (n+1) := by
  obtain ⟨xs,l,t⟩ := a
  refine ⟨none :: xs.map some,by simpa using l,?_⟩
  rintro (_|x) _ <;> simp [t]

theorem bool : Size Bool 2 :=
  ⟨[false,true],by decide,by intro x _; cases x <;> simp⟩
theorem fin (n : Nat) : Size (Fin n) n :=
  ⟨List.finRange n,by simp,fun x _ => List.mem_iff_getElem.mpr ⟨x.val,by simp,by simp⟩⟩
theorem noneEdges : Edges (fun (_ : R) (_ : C) => False) 0 :=
  ⟨[],by simp,fun _ p => p.elim⟩

theorem twoCover {A : Dig X} (h : Thin A) (x : X) :
    ∃ p : X × X, ∀ y, A x y → y = p.1 ∨ y = p.2 := by
  by_cases e : ∃ y, A x y
  · obtain ⟨y,a⟩ := e
    by_cases f : ∃ z, A x z ∧ y ≠ z
    · obtain ⟨z,b,nz⟩ := f
      refine ⟨(y,z),fun w m => ?_⟩
      by_cases eq : w = y
      · exact .inl eq
      exact .inr (Classical.byContradiction fun ne => h x
        ⟨y,z,w,a,b,m,nz,Ne.symm eq,Ne.symm ne⟩)
    · exact ⟨(y,y),fun z p => .inl (Classical.byContradiction fun n => f ⟨z,p,Ne.symm n⟩)⟩
  · exact ⟨(x,x),fun y p => (e ⟨y,p⟩).elim⟩

theorem thinEdges {A : Dig X} (a : Size X n) (h : Thin A) : Edges A (n*2) := by
  let w := fun x => Classical.choose (twoCover h x)
  apply image (prod a bool) (fun z => (z.1,if z.2 then (w z.1).1 else (w z.1).2))
  rintro ⟨x,y⟩ p
  rcases Classical.choose_spec (twoCover h x) y p with e|e
  · exact ⟨(x,true),trivial,Prod.ext rfl e.symm⟩
  · exact ⟨(x,false),trivial,Prod.ext rfl e.symm⟩

theorem graphSize {A : Dig X} (a : Size X n) (e : Edges A m) :
    Edges (graph A) (n*(2*(3*3)) + m*2) := by
  let home := fun z : X × Bool × Fin 3 × Fin 3 =>
    ((z.2.1,z.1,z.2.2.1),(!z.2.1,z.1,z.2.2.2))
  let gate := fun z : (X × X) × Bool =>
    if z.2 then ((true,z.1.2,(0:Fin 3)),(false,z.1.1,(0:Fin 3)))
    else ((false,z.1.1,0),(true,z.1.2,0))
  apply join (A:=fun e => ∃ z, home z = e)
    (B:=fun e => ∃ z, A z.1.1 z.1.2 ∧ gate z = e)
  · apply image (prod a (prod bool (prod (fin 3) (fin 3)))) home
    exact fun _ ⟨z,p⟩ => ⟨z,trivial,p⟩
  · apply image (pair e bool) gate
    exact fun _ ⟨z,p,q⟩ => ⟨z,⟨p,trivial⟩,q⟩
  rintro ⟨⟨_|_,i,k⟩,⟨_|_,j,l⟩⟩ h <;> simp [graph,SilentCore.row,rev] at h
  · rcases h with ⟨rfl,_⟩|⟨rfl,rfl,m⟩
    · exact .inl ⟨(i,false,k,l),rfl⟩
    · exact .inr ⟨((i,j),false),m,rfl⟩
  · rcases h with ⟨rfl,_⟩|⟨rfl,rfl,m⟩
    · exact .inl ⟨(i,true,k,l),rfl⟩
    · exact .inr ⟨((j,i),true),m,rfl⟩

theorem appendImage {Z T : Type} {A : Z → Prop} {B : T → Prop}
    (a : Cover A n) (f : Z → Y) (b : Cover B m) (g : T → Y)
    (h : ∀ y, Q y → (∃ z, A z ∧ f z = y) ∨ ∃ t, B t ∧ g t = y) : Cover Q (n+m) :=
  join (image a f (fun _ p => p)) (image b g (fun _ p => p)) h

namespace Tri
open TriangleBlock
variable {H G : Dig X}
def localPoint (e : TriangleBlock.Mark H) : Option (Option (Fin k)) → Node H k
  | none => .inl e.val.1
  | some none => .inl e.val.2
  | some (some i) => .inr (e,i)

theorem layer (a : Edges G n) (b : Size (TriangleBlock.Mark H) m) :
    Edges (TriangleBlock.glue H 3 G) (n + m*(5*5)) := by
  apply appendImage a (fun z => (.inl z.1,.inl z.2))
    (prod b (prod (opt (opt (fin 3))) (opt (opt (fin 3)))))
    (fun z => (localPoint z.1 z.2.1,localPoint z.1 z.2.2))
  rintro ⟨x|⟨e,i⟩,y|⟨f,j⟩⟩ p
  · exact .inl ⟨(x,y),p,rfl⟩
  · rcases (show side f x from p) with rfl|rfl
    · exact .inr ⟨(f,none,some (some j)),trivial,rfl⟩
    · exact .inr ⟨(f,some none,some (some j)),trivial,rfl⟩
  · rcases (show side e y from p) with rfl|rfl
    · exact .inr ⟨(e,some (some i),none),trivial,rfl⟩
    · exact .inr ⟨(e,some (some i),some none),trivial,rfl⟩
  · have eq : e = f := p.1
    subst f
    exact .inr ⟨(e,some (some i),some (some j)),trivial,rfl⟩

theorem markSize (h : Edges H m) : Size (TriangleBlock.Mark H) m :=
  tagged (narrow h (fun _ p => p.1))

theorem initial (h : Edges H m) : Size (TriangleBlock.Mark (TriangleCap.marks H)) m := by
  apply markSize
  apply image h (fun z => (some z.1,some z.2))
  rintro ⟨_|x,_|y⟩ p
  all_goals first | exact False.elim p | exact ⟨(x,y),p,rfl⟩

theorem host (v : Size X n) (h : Edges H m) (e : Edges G m) :
    Size (TriangleCap.Point H 3) ((n+1+m*3)+(0+m*25)*3) ∧
    Edges (TriangleCap.host H 3 G) (m+n*2+m*25+(0+m*25)*25) := by
  have b := initial h
  have c : Size (TriangleBlock.Mark (TriangleCap.outer H 3)) (0+m*25) :=
    markSize (layer noneEdges b)
  refine ⟨plus (plus (opt v) (prod b (fin 3))) (prod c (fin 3)),layer (layer ?_ b) c⟩
  apply appendImage e (fun z => (some z.1,some z.2)) (prod v bool)
    (fun z => if z.2 then (none,some z.1) else (some z.1,none))
  rintro ⟨_|x,_|y⟩ p
  · exact False.elim p
  · exact .inr ⟨(y,true),trivial,rfl⟩
  · exact .inr ⟨(x,false),trivial,rfl⟩
  · exact .inl ⟨(x,y),p,rfl⟩
end Tri

namespace Bi
variable {H G : Mat R C}
theorem layer (a : Edges G n) (b : Size (Mark H) m) :
    Edges (glue H 3 G) (n+m*(2*4)) := by
  apply appendImage a (fun z => (.inl z.1,.inl z.2))
    (prod b (prod bool (opt (fin 3))))
    (fun z => (if z.2.1 then .inr z.1 else .inl z.1.val.1,
      match z.2.2 with
      | none => .inl z.1.val.2
      | some i => .inr (z.1,i)))
  rintro ⟨x|e,y|⟨f,j⟩⟩ p
  · exact .inl ⟨(x,y),p,rfl⟩
  · have eq : x = f.val.1 := p
    subst x
    exact .inr ⟨(f,false,some j),trivial,rfl⟩
  · have eq : y = e.val.2 := p
    subst y
    exact .inr ⟨(e,true,none),trivial,rfl⟩
  · have eq : e = f := p
    subst f
    exact .inr ⟨(e,true,some j),trivial,rfl⟩

open ButterflyCap
theorem host {H A : Dig X} (v : Size X n) (h : Edges H m) :
    Size (Rows H 3) (m+1+m+(m+m*8)) ∧
    Size (Cols H 3) (n+m*3+(m+m*8)*3) ∧
    Edges (ButterflyCap.host H 3 A) (n+m*2+m*8+(m+m*8)*8) := by
  have base : Size (Mark H) m := tagged h
  have b : Size (Mark (marks H)) m := by
    apply tagged
    apply image base (fun e => (some e,e.val.2))
    rintro ⟨_|e,x⟩ p
    · exact False.elim p
    · exact ⟨e,trivial,Prod.ext rfl p⟩
  have c : Size (Mark (outer H 3)) (m+m*8) := by
    apply tagged
    apply layer _ b
    apply image base (fun e => (some e,e.val.1))
    rintro ⟨_|e,x⟩ p
    · exact False.elim p
    · exact ⟨e,trivial,Prod.ext rfl (p.resolve_right (fun q => q.2))⟩
  refine ⟨plus (plus (opt base) b) c,plus (plus v (prod b (fin 3))) (prod c (fin 3)),
    layer (layer ?_ b) c⟩
  apply appendImage v (fun x => (none,x)) (prod base bool)
    (fun z => (some z.1,if z.2 then z.1.val.1 else z.1.val.2))
  rintro ⟨_|e,x⟩ p
  · exact .inl ⟨x,trivial,rfl⟩
  · rcases (show wire H A (fun _ => True) (some e) x from p) with q|q
    · exact .inr ⟨(e,true),trivial,Prod.ext rfl q⟩
    · exact .inr ⟨(e,false),trivial,Prod.ext rfl q.1⟩
end Bi

open Online Online.Site
variable {d : Nat}
abbrev square (d : Nat) := (d+1)*(d+1)
theorem sites (d : Nat) : Size (Site d) (4 * square d) := by
  have a : Size (Idx d) (square d) :=
    up (fin _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos d))
  have b := prod (fin (d+1)) (fin (d+1))
  apply up (n:=2*square d+2*square d) _ (by omega)
  apply appendImage (prod bool a) (fun z => if z.1 then input z.2 else output z.2)
    (prod bool b) (fun z => if z.1 then Site.row z.2.1 z.2.2 else col z.2.1 z.2.2)
  rintro (i|⟨i,j⟩|⟨j,i⟩|j) _
  · exact .inl ⟨(true,i),trivial,rfl⟩
  · exact .inr ⟨(true,i,j),trivial,rfl⟩
  · exact .inr ⟨(false,j,i),trivial,rfl⟩
  · exact .inl ⟨(false,j),trivial,rfl⟩

theorem candidate (M : Matrix d) : Edges (envelope M) (88 * square d) := by
  have t : Thin (allOn M) := capacity outThin noOut
  exact up (graphSize (sites d) (thinEdges (sites d) t)) (by omega)

/-- A single quadratic bound for every snapshot, with both sides of the
    bipartite host counted and both orientations of ordinary edges charged. -/
theorem quadratic (M : Matrix d) (u v : Vec d) (p : Nat) :
    let D := frame M u v p
    Size (Vertex (Site d)) (24 * square d) ∧
    Edges (graph D) (88 * square d) ∧
    Size (TriangleCap.Point (envelope M) 3) (6889 * square d) ∧
    Edges (triGraph M D) (57336 * square d) ∧
    Size (ButterflyCap.Rows (directed M) 3) (969 * square d) ∧
    Size (ButterflyCap.Cols (directed M) 3) (2664 * square d) ∧
    Edges (biGraph M D) (7240 * square d) := by
  have pos : 0 < square d := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have a : Size (Vertex (Site d)) (24*square d) :=
    up (prod bool (prod (sites d) (fin 3))) (by omega)
  have b := candidate M
  have c : Edges (graph (frame M u v p)) (88*square d) :=
    narrow b (fun z => frameGraph M u v p z.1 z.2)
  have l : Edges (directed M) (88*square d) := narrow b (fun _ h => h.2)
  obtain ⟨x,y⟩ := Tri.host a b c
  obtain ⟨s,t,w⟩ := Bi.host (A:=SilentCones.left (frame M u v p)) a l
  exact ⟨a,c,up x (by omega),up y (by omega),up s (by omega),up t (by omega),up w (by omega)⟩

end HostSize
