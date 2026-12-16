import MutualSupport

namespace MutualEdit
open MutualSupport
variable {A V : Type} {G H : Host V A}

structure Map (G H : Host V A) (f : V → V) : Prop where
  label : ∀ v, H.col (f v) = G.col v
  same : H.need = G.need
  edge : ∀ u v, G.adj u v → H.adj (f u) (f v)

theorem liveMap {f} (m : Map G H f) {u} (h : Live G u) : Live H (f u) := by
  refine ⟨fun v => ∃ w, Live G w ∧ f w = v,?_,u,h,rfl⟩
  rintro _ ⟨w,p,rfl⟩ b n
  rw [m.label,m.same] at n
  obtain ⟨v,e,c,l⟩ := unfoldLive G p b n
  exact ⟨f v,m.edge w v e,(m.label v).trans c,v,l,rfl⟩

theorem partMap {f} (m : Map G H f) {u} (h : Part G u) : Part H (f u) := by
  obtain ⟨g,⟨c,e⟩,p⟩ := h
  refine ⟨fun i => f (g i),⟨fun i => (m.label _).trans (c i),?_⟩,?_⟩
  · intro i j n
    rw [m.same] at n
    exact m.edge _ _ (e i j n)
  · simp [m.label,p]

-- Fold the marked endpoint onto a given peer in the old host.
theorem copy (x r : V) (col : H.col = G.col) (same : H.need = G.need)
    (up : ∀ u v, G.adj u v → H.adj u v)
    (away : ∀ u v, u ≠ x → v ≠ x → H.adj u v → G.adj u v)
    (diff : r ≠ x) (label : H.col r = H.col x)
    (simple : ¬ H.adj x x)
    (peer : ∀ v, H.adj x v ↔ H.adj r v) :
    (Live H x ↔ Live G r) ∧ (Part H x ↔ Part G r) ∧
    ∀ v, v ≠ x → (Live H v ↔ Live G v) ∧ (Part H v ↔ Part G v) := by
  classical
  let f (u : V) := if u = x then r else u
  let g (u : V) := if u = r then x else u
  have dn : Map H G f := by
    refine ⟨?_,same.symm,?_⟩
    · intro u
      rw [← col]
      by_cases d : u = x <;> simp [f,d,label]
    intro u v e
    by_cases a : u = x
    · subst u
      have b : v ≠ x := fun q => simple (q ▸ e)
      simpa [f,b] using away r v diff b ((peer v).mp e)
    by_cases b : v = x
    · subst v
      simpa [f,a] using G.sym (away r u diff a ((peer u).mp (H.sym e)))
    simpa [f,a,b] using away u v a b e
  have back : Map G H g := by
    refine ⟨?_,same,?_⟩
    · intro u
      rw [← col]
      by_cases d : u = r <;> simp [g,d,label]
    have one (u v) (e : H.adj u v) : H.adj (g u) v := by
      by_cases d : u = r
      · subst u
        simpa [g] using (peer v).mpr e
      simpa [g,d] using e
    exact fun u v e => H.sym (one _ _ (H.sym (one u v (up u v e))))
  have incl : Map G H id := ⟨fun u => congrFun col u,same,up⟩
  refine ⟨?_,?_,?_⟩
  · constructor
    · simpa [f] using (liveMap dn (u := x))
    · simpa [g] using (liveMap back (u := r))
  · constructor
    · simpa [f] using (partMap dn (u := x))
    · simpa [g] using (partMap back (u := r))
  · intro v d
    exact ⟨⟨by simpa [f,d] using (liveMap dn (u := v)),liveMap incl⟩,
      ⟨by simpa [f,d] using (partMap dn (u := v)),partMap incl⟩⟩

end MutualEdit
