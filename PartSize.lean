import PartOnline

namespace PartSize
open PartCore PartOnline SilentCore HostSize Online
variable {X : Type} {n m d : Nat}
theorem roles : Size Role 7 :=
  ⟨[.a,.b,.l,.r,.u,.v,.w],by decide,by intro x _; cases x <;> simp⟩
theorem colors : Size Color 3 :=
  ⟨[.A,.B,.C],by decide,by intro x _; cases x <;> simp⟩

theorem edges {A : Dig X} (a : Size X n) (b : Edges A m) :
    Edges (net A) (n*(7*7)+m*2) := by
  apply appendImage (prod a (prod roles roles)) (fun z => ((z.1,z.2.1),(z.1,z.2.2)))
    (pair b bool) (fun z => if z.2 then ((z.1.1,.a),(z.1.2,.b)) else
      ((z.1.2,.b),(z.1.1,.a)))
  rintro ⟨⟨i,k⟩,⟨j,o⟩⟩ p
  simp only [net] at p
  rcases p with ⟨rfl,_⟩|⟨rfl,rfl,q⟩|⟨rfl,rfl,q⟩
  · exact .inl ⟨(i,k,o),trivial,rfl⟩
  · exact .inr ⟨((i,j),true),⟨q,trivial⟩,rfl⟩
  · exact .inr ⟨((j,i),false),⟨q,trivial⟩,rfl⟩

open PartBlock (glue slot paint)
theorem layer {G H : Dig X} {c : X → Option Color}
    (a : Edges G n) (b : Size (TriangleBlock.Mark H) m) :
    Edges (glue c H G) (n + m*(8*8)) := by
  have q := prod (opt colors) bool
  apply appendImage a (fun z => (.inl z.1,.inl z.2))
    (prod b (prod q q)) (fun z =>
      (slot c z.1 z.2.1.1 z.2.1.2,slot c z.1 z.2.2.1 z.2.2.2))
  rintro ⟨x|x,y|y⟩ p
  · exact .inl ⟨(x,y),p,rfl⟩
  all_goals
    obtain ⟨_,e,⟨i,u⟩,⟨j,v⟩⟩ := p
    exact .inr ⟨(e,(_,i),(_,j)),trivial,Prod.ext u v⟩

theorem total {G H : Dig X} {c : X → Color}
    (v : Size X n) (h : Edges H m) (e : Edges G m) :
    Size (PartCone.Point c H) ((n+1+m*8)+(0+m*64)*8) ∧
    Edges (PartCone.host c H G) (m+n*2+m*64+(0+m*64)*64) := by
  have b := Tri.initial h
  have z : Size (TriangleBlock.Mark (PartCone.outer c H)) (0+m*64) :=
    Tri.markSize (layer noneEdges b)
  have q := prod (opt colors) bool
  refine ⟨plus (plus (opt v) (prod b q)) (prod z q),layer (layer ?_ b) z⟩
  apply appendImage e (fun a => (some a.1,some a.2)) (prod v bool)
    (fun a => if a.2 then (none,some a.1) else (some a.1,none))
  rintro ⟨_|x,_|y⟩ p
  · exact False.elim p
  · exact .inr ⟨(y,true),trivial,rfl⟩
  · exact .inr ⟨(x,false),trivial,rfl⟩
  · exact .inl ⟨(x,y),p,rfl⟩

theorem quadratic (M : Matrix d) (u v : Vec d) (p : Nat) :
    Size (Node (Site d)) (28*square d) ∧ Edges (g M u v p) (212*square d) ∧
    Size (PartCone.Point col (ground M)) (110268*square d+1) ∧
    Edges (f M u v p) (882188*square d) := by
  have a : Size (Node (Site d)) (28*square d) := up (prod (sites d) roles) (by omega)
  have h : Edges (ground M) (212*square d) :=
    up (edges (sites d) (thinEdges (sites d) (capacity outThin noOut))) (by omega)
  have e : Edges (g M u v p) (212*square d) := narrow h (fun _ => within _ _ _ _ _ _)
  obtain ⟨x,y⟩ := total (c:=col) a h e
  exact ⟨a,e,up x (by omega),up y (by omega)⟩
end PartSize
