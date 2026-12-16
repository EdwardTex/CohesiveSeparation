import CloneSupport

/- A subset P of clean objects may fail the replacement condition. If P
   is supported in the larger system, a single missing old bit there settles
   the global question. Otherwise the entire clean restriction is exact. -/
namespace PinRead
open CloneSupport Keyed DeltaFamily Cone
variable {A I K W : Type} {G H : Graph A I K W} {P C : SetOf A} {x : A}

structure Test (G H : Graph A I K W) (C P : SetOf A) : Prop where
  up : ∀ S, sub (step H S) (step G S)
  obj : ∀ a, C a → G.obj a → H.obj a
  pins : sub P C
  supported : ∃ F, sub P F ∧ sub F (step G F)
  demand : ∀ a i, C a → H.asks a i → G.asks a i ∧ H.need a i ≤ G.need a i
  repair : ∀ a i k w, C a → ¬P a → H.asks a i → G.rule a i k w →
    copy G H C a i w k ∨ Many (H.need a i) (copy G H C a i w)

theorem sound (h : Test G H C P) : sub P (live G) :=
  fun a p => h.supported.elim fun F q => ⟨F,q.2,q.1 a p⟩

theorem exact (h : Test G H C P) (ok : sub P (live H)) (c : C x) :
    live G x ↔ live H x := by
  constructor
  · intro p
    let T := fun y => (C y ∧ live G y) ∨ live H y
    have right : sub (live H) (step H T) :=
      comp greatest (mono H (fun _ r => .inr r))
    refine ⟨T,?_,.inl ⟨c,p⟩⟩
    rintro a (⟨m,l⟩|r)
    · by_cases b : P a
      · exact right _ (ok _ b)
      have q := greatest _ l
      refine ⟨h.obj _ m q.1,fun i d => ?_⟩
      obtain ⟨g,l'⟩ := h.demand _ i m d
      let good := fun k => ∃ t, H.rule a i k t ∧ sub (H.dep t) T
      have use : ∀ w, sub (G.dep w) (live G) → sub (copy G H C a i w) good := by
        rintro w s k ⟨t,r,z⟩
        refine ⟨t,r,fun y e => ?_⟩
        obtain ⟨u,f,v,j,n,rfl⟩ := z _ e
        exact .inl ⟨u,invariant G f v j (s _ n)⟩
      by_cases full : Many (H.need a i) good
      · exact full
      apply BlockTools.weaken l'
      refine BlockTools.mono ?_ (q.2 i g)
      rintro k ⟨w,t,r⟩
      exact (h.repair _ _ _ _ m b d t).elim (use w r k)
        (fun z => (full (BlockTools.mono (use w r) z)).elim)
    exact right _ r
  rintro ⟨S,s,p⟩
  exact ⟨S,comp s (h.up S),p⟩

/-- A self-supporting set may also use dirty objects. The exceptional
    clean part is its intersection with C. -/
theorem decideAll (h : Test G H C P) (rep : A → A)
    (clean : ∀ a, C (rep a)) (eq : ∀ a, live G a ↔ live G (rep a)) :
    (∃ a, H.obj a ∧ live G a ∧ ¬live H a) ↔
    (∃ a, P a ∧ ¬live H a) ∨ (∃ a, H.obj a ∧ live H (rep a) ∧ ¬live H a) := by
  constructor
  · rintro ⟨a,o,g,n⟩
    by_cases p : sub P (live H)
    · exact .inr ⟨a,o,(exact h p (clean a)).mp ((eq a).mp g),n⟩
    exact .inl (Classical.byContradiction fun no =>
      p fun y t => Classical.byContradiction fun z => no ⟨y,t,z⟩)
  rintro (⟨a,p,n⟩|⟨a,o,⟨S,s,t⟩,n⟩)
  · have u := sound h _ p
    exact ⟨a,h.obj _ (h.pins _ p) (greatest _ u).1,u,n⟩
  exact ⟨a,o,(eq a).mpr ⟨S,comp s (h.up S),t⟩,n⟩

end PinRead
