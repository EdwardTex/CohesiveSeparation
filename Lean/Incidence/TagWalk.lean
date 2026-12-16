import TagCone

/- A second tag gives a continuation of a directed edge. Two such
   continuations at a point characterize its two-tag core membership. -/
namespace TagWalk
open Cone TagCone
variable {V K : Type} {G : Rel V} {D : V → Prop} {c : V → K}
  {v w : V}

def two (c : V → K) (P : V → Prop) :=
  ∃ v w, P v ∧ P w ∧ c v ≠ c w

theorem pair {P : V → Prop} :
    quota (fun _ : Unit => 2) (fun _ => c) P ↔ two c P := by
  constructor
  · intro h
    obtain ⟨f,m,i⟩ := h ()
    obtain ⟨v,p,r⟩ := m 0
    obtain ⟨w,q,s⟩ := m 1
    exact ⟨v,w,p,q,fun eq => absurd (i 0 1 (r.symm.trans (eq.trans s))) (by decide)⟩
  · rintro ⟨v,w,p,q,n⟩ _
    refine ⟨fun i => if i.val = 0 then c v else c w,?_,?_⟩
    · intro i
      dsimp only
      split
      · exact ⟨v,p,rfl⟩
      · exact ⟨w,q,rfl⟩
    · intro i j e
      have hi : i.val < 2 := i.isLt
      have hj : j.val < 2 := j.isLt
      dsimp only at e
      split at e <;> split at e
      · omega
      · exact absurd e n
      · exact absurd e.symm n
      · omega

def run (G : Rel V) (D : V → Prop) (c : V → K) (v w : V) :=
  ∃ R : Rel V, R v w ∧
    ∀ a b, R a b → D a ∧ D b ∧ G a b ∧ ∃ d, R b d ∧ c a ≠ c d

theorem continueAt (r : run G D c v w) :
    D v ∧ D w ∧ G v w ∧ ∃ u, run G D c w u ∧ c v ≠ c u := by
  obtain ⟨R,h,s⟩ := r
  obtain ⟨a,b,e,u,p,n⟩ := s v w h
  exact ⟨a,b,e,u,⟨R,p,s⟩,n⟩

theorem walkCore (sym : ∀ a b, G a b → G b a) :
    core G (fun _ : Unit => 2) (fun _ => c) D v ↔
    two c (run G D c v) := by
  constructor
  · rintro ⟨S,h,p⟩
    let R : Rel V := fun a b => S a ∧ S b ∧ G a b
    have r : ∀ a b, R a b → run G D c a b := by
      intro a b e
      refine ⟨R,e,?_⟩
      rintro i j ⟨l,m,n⟩
      refine ⟨(h _ l).1,(h _ m).1,n,?_⟩
      obtain ⟨x,y,f,g,t⟩ := pair.mp (h _ m).2
      by_cases u : c i = c x
      · exact ⟨y,⟨m,g.2,g.1⟩,u.symm ▸ t⟩
      exact ⟨x,⟨m,f.2,f.1⟩,u⟩
    obtain ⟨a,b,l,m,n⟩ := pair.mp (h v p).2
    exact ⟨a,b,r v a ⟨p,l.2,l.1⟩,r v b ⟨p,m.2,m.1⟩,n⟩
  · rintro ⟨a,b,l,m,n⟩
    -- Join both forward paths through v. A state records a backward
    -- continuation at its first point and a forward one at its second.
    let S := fun i => two c (run G D c i)
    have extendRun : ∀ i j k, run G D c i j → run G D c i k →
        c j ≠ c k → run G D c j i := by
      intro i j k x y e
      have t := continueAt x
      refine ⟨fun u z => (u = j ∧ z = i) ∨ run G D c u z, .inl ⟨rfl,rfl⟩,?_⟩
      rintro u z (⟨rfl,rfl⟩|s)
      · exact ⟨t.2.1,t.1,sym _ _ t.2.2.1,_,.inr y,e⟩
      obtain ⟨p,q,g,d,h,w⟩ := continueAt s
      exact ⟨p,q,g,d,.inr h,w⟩
    have next : ∀ i j k, run G D c i j → run G D c i k →
        c j ≠ c k → G i j ∧ S j := by
      intro i j k x y e
      obtain ⟨_,_,g,d,h,w⟩ := continueAt x
      exact ⟨g,i,d,extendRun i j k x y e,h,w⟩
    refine ⟨S,?_,a,b,l,m,n⟩
    rintro i ⟨j,k,x,y,e⟩
    exact ⟨(continueAt x).1,pair.mpr ⟨j,k,next _ _ _ x y e,next _ _ _ y x (Ne.symm e),e⟩⟩

end TagWalk
