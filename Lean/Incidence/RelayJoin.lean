import BlendUnit

namespace RelayJoin
open BlendScale BlendUnit
variable {V : Type} {B C : Edge V} {a b : V}

structure MeetTwo (B C : Edge V) (a b : V) : Prop where
  diff : a ≠ b
  left : B a ∧ C a
  right : B b ∧ C b
  only : ∀ x, B x → C x → x = a ∨ x = b
  moreB : ∃ x, B x ∧ x ≠ a ∧ x ≠ b
  moreC : ∃ x, C x ∧ x ≠ a ∧ x ≠ b

theorem symm (h : MeetTwo B C a b) : MeetTwo C B a b :=
  ⟨h.diff,h.left.symm,h.right.symm,fun x u v => h.only x v u,h.moreC,h.moreB⟩

theorem rev (h : MeetTwo B C a b) : MeetTwo B C b a := by
  obtain ⟨x,u,v,w⟩ := h.moreB
  obtain ⟨y,d,e,f⟩ := h.moreC
  exact ⟨h.diff.symm,h.right,h.left,fun i r s => (h.only i r s).symm,
    ⟨x,u,w,v⟩,⟨y,d,f,e⟩⟩

def facets (B : Edge V) (e : Edge V) := ∃ i, B i ∧ e = drop B i

theorem one (h : MeetTwo B C a b) {L : SetE V}
    (u : full L B) (v : full L C) : hits L (drop B a) := by
  obtain ⟨i,d,s,t⟩ := h.moreB
  obtain ⟨j,x,y,z⟩ := h.moreC
  refine ⟨drop B b,drop C j,u _ h.right.1,v j x,
    ⟨i,⟨d,s⟩,d,t⟩,⟨a,⟨h.left.1,h.diff⟩,h.left.2,Ne.symm y⟩,
    ⟨b,⟨h.right.1,h.diff.symm⟩,h.right.2,Ne.symm z⟩,?_⟩
  rintro ⟨k,l,m,n⟩
  exact (h.only _ l.1 n.1).elim l.2 m.2

theorem both (h : MeetTwo B C a b) {L : SetE V}
    (u : full L B) (v : full L C) {e : Edge V} (r : facets B e) :
    covered L e ∧ hits L e := by
  obtain ⟨i,m,rfl⟩ := r
  refine ⟨⟨B,i,m,rfl,u⟩,?_⟩
  by_cases x : i = a
  · exact x.symm ▸ one h u v
  by_cases y : i = b
  · exact y.symm ▸ one (rev h) u v
  obtain ⟨j,d,s,t⟩ := h.moreC
  refine ⟨drop C a,drop C b,v _ h.left.2,v _ h.right.2,
    ⟨b,⟨h.right.1,Ne.symm y⟩,h.right.2,h.diff.symm⟩,
    ⟨j,⟨d,s⟩,d,t⟩,⟨a,⟨h.left.1,Ne.symm x⟩,h.left.2,h.diff⟩,?_⟩
  rintro ⟨k,l,r,n⟩
  exact (h.only k l.1 r.1).elim r.2 n.2

theorem joined (h : MeetTwo B C a b) :
    feasible (fun e => facets B e ∨ facets C e) := by
  let L : SetE V := fun e => facets B e ∨ facets C e
  have u : full L B := fun i m => .inl ⟨i,m,rfl⟩
  have v : full L C := fun i m => .inr ⟨i,m,rfl⟩
  exact fun _ w => w.elim (both h u v) (both (symm h) v u)

end RelayJoin
