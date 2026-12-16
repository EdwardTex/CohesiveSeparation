import FanStrip

namespace FanPrune
open BlendUnit RelayJoin FiveRead FanStrip

variable {V : Type} {A W : SetE V} {B E : Edge V}

def extendOld (A W : SetE V) : SetE V :=
  fun D => W D ∨ full (kept A) D

theorem extendPaid (ok : paid W) : paid (extendOld A W) := by
  have inc : ∀ e, kept A e → records (extendOld A W) e := by
    intro e h
    obtain ⟨D,i,m,r,u⟩ := (stable A e h).1
    exact ⟨D,.inr u,i,m,r⟩
  rintro _ ⟨D,(h|h),i,m,rfl⟩
  · exact move (fun _ ⟨Q,b,c⟩ => ⟨Q,.inl b,c⟩) (ok _ ⟨D,h,i,m,rfl⟩)
  · exact move inc (stable A _ (h i m)).2

-- Only the local geometry supplies these hypotheses. "transfer"
-- reconstructs support even for a record no longer in the trial pool.
structure Trial (A W : SetE V) (B : Edge V) (S : Type) where
  init : S
  pool : S → SetE V
  gone : S → SetE V
  valid : S → Prop
  start : valid init
  empty : ∀ x, ¬gone init x
  preserveOther : ∀ s, valid s → ∀ D, W D → D ≠ B → pool s D
  bound : ∀ s, valid s → ∀ D, pool s D → full A D ∨ (W D ∧ D ≠ B)
  transfer : ∀ s, valid s → ∀ f, records (extendOld A W) f → hits (records (pool s)) f
  reject : ∀ s, valid s → ∀ f, records (pool s) f → ¬hits (records (pool s)) f →
    ¬records (extendOld A W) f →
    ∃ x, ¬gone s x ∧ facets B x ∧ A x ∧ (kept A x → kept A f) ∧
      ((∃ y z, gone s y ∧ gone s z ∧ y ≠ z) → touch A B) ∧
      ((¬∃ y z, gone s y ∧ gone s z ∧ y ≠ z) →
        ∃ t, valid t ∧ ∀ y, gone t y ↔ y = x ∨ gone s y)

theorem extract {S : Type} (p : Trial A W B S) :
    (touch A B ∧ many A B) ∨
    ∃ U, paid U ∧ (∀ D, W D → D ≠ B → U D) ∧
      (∀ D, U D → full A D ∨ (W D ∧ D ≠ B)) := by
  by_cases exit : ∃ s, p.valid s ∧ paid (p.pool s)
  · obtain ⟨s,h,v⟩ := exit
    exact .inr ⟨_,v,p.preserveOther s h,p.bound s h⟩
  left
  have next (s : S) (v : p.valid s) :
      ∃ x, ¬p.gone s x ∧ missing A B x ∧
        ((∃ y z, p.gone s y ∧ p.gone s z ∧ y ≠ z) → touch A B) ∧
        ((¬∃ y z, p.gone s y ∧ p.gone s z ∧ y ≠ z) →
          ∃ t, p.valid t ∧ ∀ y, p.gone t y ↔ y = x ∨ p.gone s y) := by
    have bad : ∃ f, records (p.pool s) f ∧ ¬hits (records (p.pool s)) f := by
      apply Classical.byContradiction
      exact fun n => exit ⟨s,v,fun f m => Classical.byContradiction fun b => n ⟨f,m,b⟩⟩
    obtain ⟨f,m,b⟩ := bad
    have no : ¬records (extendOld A W) f := fun r => b (p.transfer s v f r)
    obtain ⟨x,n,d,a,k,t,u⟩ := p.reject s v f m b no
    refine ⟨x,n,⟨d,a,fun old => no ?_⟩,t,u⟩
    obtain ⟨D,i,l,r,h⟩ := (stable A f (k old)).1
    exact ⟨D,.inr h,i,l,r⟩
  obtain ⟨x,_,mx,_,r⟩ := next _ p.start
  obtain ⟨s,v,h⟩ := r (fun ⟨a,_,b,_⟩ => p.empty a b)
  have sx := (h x).mpr (.inl rfl)
  have only a (m : p.gone s a) := ((h a).mp m).resolve_right (p.empty a)
  obtain ⟨y,n,my,_,r'⟩ := next s v
  obtain ⟨t,w,k⟩ := r' (fun ⟨a,b,u,d,q⟩ => q ((only a u).trans (only b d).symm))
  have ty := (k y).mpr (.inl rfl)
  have tx := (k x).mpr (.inr sx)
  have diff : x ≠ y := fun eq => n (eq ▸ sx)
  obtain ⟨z,nz,mz,last,_⟩ := next t w
  exact ⟨last ⟨x,y,tx,ty,diff⟩,x,y,z,diff,fun eq => nz (eq ▸ tx),
    fun eq => nz (eq ▸ ty),mx,my,mz⟩

theorem withdraw {S : Type} (plans : ∀ W, allowed A E W → paid W →
    ∀ B, W B → born A E B → Nonempty (Trial A W B S)) : Withdraw A E := by
  intro W l v B m b
  obtain ⟨p⟩ := plans W l v B m b
  exact extract p

end FanPrune
