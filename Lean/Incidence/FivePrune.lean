import FiveRead

namespace FivePrune
open BlendUnit RelayJoin FiveRead
variable {V : Type} {A : SetE V} {B E : Edge V}

-- Union of the OLD simplices that are complete in the new greatest set.
def survivors (A : SetE V) (E : Edge V) : SetE V :=
  fun f => ∃ D, full A D ∧ full (kept (put A E)) D ∧ facets D f

theorem surviving (f : Edge V) (h : survivors A E f) :
    A f ∧ covered (survivors A E) f ∧ kept (put A E) f := by
  obtain ⟨D,u,v,i,m,rfl⟩ := h
  exact ⟨u _ m,⟨D,i,m,rfl,fun j k => ⟨D,u,v,j,k,rfl⟩⟩,v _ m⟩

theorem split (site : Site A B E) (f : Edge V) (h : kept (put A E) f) :
    facets B f ∨ survivors A E f := by
  obtain ⟨D,i,m,k,u⟩ := (stable _ f h).1
  by_cases b : facets D E
  · have eq := site.unique D (fun j n => available (u j n)) b
    exact .inl (eq ▸ (show facets D f from ⟨i,m,k⟩))
  · exact .inr ⟨D,fun j n => (show BlendUnit.insert A E _ from available (u j n)).resolve_right
      (fun t => b ⟨j,n,t.symm⟩),u,i,m,k⟩

-- If the new witnesses can all be transferred to a pool of old simplices,
-- then every record outside B was already live.
theorem liftPool (site : Site A B E) (P : SetE V)
    (sub : ∀ e, P e → A e) (cov : ∀ e, P e → covered P e)
    (inc : ∀ e, survivors A E e → P e)
    (ok : ∀ e, P e → hits P e) : tight A B E := by
  intro e h
  rcases split site _ h with m|m
  · exact .inr m
  exact .inl ⟨P,sub,fun x a => ⟨cov _ a,ok _ a⟩,inc _ m⟩

-- A state tracks the main facets whose individual backups were removed.
-- The local trace checks supply transfer, the next rejected backup,
-- and the two-point contact on the third rejection.
structure Plan (A : SetE V) (B E : Edge V) (S : Type) where
  start : S
  pool : S → SetE V
  gone : S → SetE V
  valid : S → Prop
  init : valid start
  empty : ∀ x, ¬gone start x
  old : ∀ s, valid s → ∀ e, pool s e → A e
  cover : ∀ s, valid s → ∀ e, pool s e → covered (pool s) e
  outer : ∀ s, valid s → ∀ e, survivors A E e → pool s e
  absent : ∀ s, valid s → ∀ e, gone s e → missing A B e
  reject : ∀ s, valid s → ∀ e, pool s e → ¬hits (pool s) e →
    ∃ f, ¬gone s f ∧ missing A B f ∧
      ((∃ x y, gone s x ∧ gone s y ∧ x ≠ y) → touch A B) ∧
      ((¬∃ x y, gone s x ∧ gone s y ∧ x ≠ y) →
        ∃ t, valid t ∧ ∀ x, gone t x ↔ x = f ∨ gone s x)

theorem prune {S : Type} (site : Site A B E) (p : Plan A B E S) :
    tight A B E ∨ (touch A B ∧ many A B) := by
  by_cases yes : tight A B E
  · exact .inl yes
  have next (s : S) (v : p.valid s) : ∃ e, p.pool s e ∧ ¬hits (p.pool s) e := by
    apply Classical.byContradiction
    intro n
    exact yes (liftPool site _ (p.old s v) (p.cover s v) (p.outer s v)
      (fun e h => Classical.byContradiction fun b => n ⟨e,h,b⟩))
  have v := p.init
  obtain ⟨e,h,b⟩ := next _ v
  obtain ⟨x,_,mx,_,st⟩ := p.reject _ v _ h b
  obtain ⟨s,u,hs⟩ := st (fun ⟨y,_,a,_⟩ => p.empty y a)
  have sx := (hs x).mpr (.inl rfl)
  obtain ⟨i,j,k⟩ := next _ u
  obtain ⟨y,ny,my,_,st2⟩ := p.reject _ u _ j k
  have only (a) (ha : p.gone s a) := ((hs a).mp ha).resolve_right (p.empty a)
  obtain ⟨t,w,ht⟩ := st2 (fun ⟨a,b,ha,hb,d⟩ => d ((only a ha).trans (only b hb).symm))
  have ty := (ht y).mpr (.inl rfl)
  have tx := (ht x).mpr (.inr sx)
  have xy : x ≠ y := fun a => ny (a ▸ sx)
  obtain ⟨l,m,n⟩ := next _ w
  obtain ⟨z,nz,mz,contact,_⟩ := p.reject _ w _ m n
  exact .inr ⟨contact ⟨x,y,tx,ty,xy⟩,x,y,z,xy,
    fun a => nz (a ▸ tx),fun a => nz (a ▸ ty),mx,my,mz⟩

end FivePrune
