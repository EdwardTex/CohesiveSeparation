import OverlapSelect

/- Obstructions of different sizes may become minimal on opposite sides.
   Reveal every position of a local edge hidden inside a residual edge.
   This preserves the thinning term and increases only the tree depth. -/
namespace MaskedTree
open DeltaFamily RankJoin EditPacking OverlapTree OverlapSelect OverlapRepair
variable {V : Type} {H R : Family V} {F M : List (SetOf V)}
  {D W : List V} {K a b t : Nat}

def covered (H R : Family V) (W : List V) :=
  ∀ E, R E → ∀ e, H e → sub e E → sub e (pts W)

theorem liveFree (cov : covered H R W) (m : ∀ X ∈ M, maximal (avoids H) X) :
    compatible H R M W := by
  intro X hx E he l e d s
  exact (m X hx).1 e d fun v hv => l v (s v hv) (cov E he e d s v hv)

theorem count (loc : locality H a b K) (all : ∀ v, v ∈ D)
    (cov : covered H R W)
    (targets : ∀ X ∈ M, maximal (avoids R) X)
    (ranked : ∀ E, R E → ∃ L : List V, L.length ≤ a ∧ sub E (pts L))
    (c : closed H F []) (nd : M.Nodup) (m : M ⊆ F) (t : Nat) :
    (K+1)^t * M.length ≤ K^t * F.length +
      (K+1)^t * 2^(depth t a b a W.length + W.length) := by
  apply aggregate
  apply reveal c nd m (by simp [fixed,agree]) W
  intro G N closedG n u v f
  have ok : compatible H R N W :=
    liveFree cov (fun X hx => closedG.2.1 X (u hx))
  apply construct loc all ok f (fun X hx => targets X (v hx)) _ (Nat.le_refl a)
    closedG n u (Nat.le_refl _)
  intro X _ E h _
  obtain ⟨L,n,s⟩ := ranked E h
  exact ⟨L,n,fun x hx _ => s x hx⟩

/-- A mask for z counts vertices of smaller obstructions contained in a
    larger obstruction through z, with z outside the smaller one. -/
def masks (P Q : Family V) (B : V → List V) :=
  ∀ e, P e → avoids Q e → ∀ f, Q f → sub e f →
    ∀ z, f z → ¬e z → sub e (pts (B z))

def localEdges (P : Family V) (A : SetOf V) : Family V :=
  fun e => P e ∧ sub e A

def traces (Q : Family V) (A : SetOf V) (J : List V) : Family V :=
  fun E => ∃ f, Q f ∧ sub f (union A (pts J)) ∧ E = fun x => f x ∧ A x

variable {P Q : Family V} {A X : SetOf V} {J : List V}

theorem cover (feas : avoids Q A) {B : V → List V} (h : masks P Q B) :
    covered (localEdges P A) (traces Q A J) (J.flatMap B) := by
  rintro E ⟨f,g,u,rfl⟩ e ⟨p,k⟩ s
  have ex : ∃ z, f z ∧ ¬A z := Classical.byContradiction fun n =>
    feas f g fun z hz => Classical.byContradiction fun y => n ⟨z,hz,y⟩
  obtain ⟨z,hz,out⟩ := ex
  have l := h e p (downward Q _ _ k feas) f g (fun i hi => (s i hi).1)
    z hz (fun i => out (k _ i))
  exact fun x hx => List.mem_flatMap.mpr ⟨z,(u z hz).resolve_left out,l x hx⟩

theorem size (J : List V) (B : V → List V) (n : ∀ z, (B z).length ≤ b) :
    (J.flatMap B).length ≤ J.length * b :=
  upper _ (fun z _ => n z)

theorem traceFace (x : sub X A) (sep : ∀ v ∈ J, ¬A v) :
    avoids (traces Q A J) X ↔ avoids Q (union X (pts J)) := by
  constructor
  · intro h f g s
    apply h (fun v => f v ∧ A v)
    · exact ⟨f,g,fun v hv => (s v hv).imp_left (x v),rfl⟩
    exact fun v hv => (s v hv.1).resolve_right (fun y => sep v y hv.2)
  rintro h _ ⟨f,g,u,rfl⟩ s
  exact h f g fun v hv => (u v hv).imp_left fun y => s v ⟨hv,y⟩

def extendOutside (A X : SetOf V) : SetOf V := fun v => X v ∨ ¬A v

theorem inject {Y : SetOf V} (x : sub X A) (y : sub Y A)
    (h : extendOutside A X = extendOutside A Y) : X = Y := by
  apply funext
  intro v
  apply propext
  constructor
  · intro u
    have t : extendOutside A Y v := h ▸ (show extendOutside A X v from .inl u)
    exact t.resolve_right (fun z => z (x v u))
  intro u
  have t : extendOutside A X v := h.symm ▸ (show extendOutside A Y v from .inl u)
  exact t.resolve_right (fun z => z (y v u))

theorem lift (U : Family V) (support : ∀ e, H e → sub e A)
    (matchOn : ∀ Y, sub Y A → (avoids H Y ↔ U Y)) (m : NetDelta.inside U A X) :
    maximal (avoids H) (extendOutside A X) := by
  constructor
  · intro e g s
    apply (matchOn X m.1.2).mpr m.1.1 e g
    exact fun v hv => (s v hv).resolve_right (fun h => h (support e g v hv))
  intro T t s v hv
  by_cases u : A v
  · have k : sub (LinkWalk.meet T A) A := fun _ y => y.2
    have ok := (matchOn _ k).mp (downward H _ _ (fun _ y => y.1) t)
    exact .inl (m.2 _ ⟨ok,k⟩ (fun i a => ⟨s i (.inl a),m.1.2 i a⟩) v ⟨hv,u⟩)
  exact .inr u

theorem both (x : NetDelta.inside (avoids P) A X)
    (y : shore (avoids Q) A (pts J) X) (sep : ∀ v ∈ J, ¬A v) :
    maximal (avoids (localEdges P A)) (extendOutside A X) ∧
    maximal (avoids (traces Q A J)) (extendOutside A X) := by
  constructor
  · apply lift _ (fun e g => g.2) _ x
    intro Y k
    exact ⟨fun t e g s => t e ⟨g,comp s k⟩ s,fun t e g => t e g.1⟩
  · apply lift _ _ (fun _ k => traceFace k sep) y
    rintro e ⟨f,_,_,rfl⟩ v hv
    exact hv.2

theorem traceRank (feas : avoids Q A)
    (ranked : ∀ f, Q f → ∃ L : List V, L.length ≤ a+1 ∧ sub f (pts L)) :
    ∀ E, traces Q A J E → ∃ L : List V, L.length ≤ a ∧ sub E (pts L) := by
  classical
  rintro E ⟨f,g,u,rfl⟩
  obtain ⟨L,k,s⟩ := ranked f g
  have ex : ∃ z, f z ∧ ¬A z := Classical.byContradiction fun n =>
    feas f g fun z hz => Classical.byContradiction fun y => n ⟨z,hz,y⟩
  obtain ⟨z,hz,out⟩ := ex
  refine ⟨L.erase z,?_,fun i h => (List.mem_erase_of_ne
    (show i ≠ z from fun q => out (q ▸ h.2))).mpr (s i h.1)⟩
  rw [List.length_erase_of_mem (s z hz)]
  omega

/-- One mask list entry per visible obstruction at z. The input rows
    need only cover the obstruction, so repeated vertices are harmless. -/
theorem certificateBound (all : ∀ v, v ∈ D) (feas : avoids Q A)
    (sep : ∀ v ∈ J, ¬A v)
    (ranked : ∀ f, Q f → ∃ L : List V, L.length ≤ a+1 ∧ sub f (pts L))
    (B : V → List (List V)) (cap : ∀ z, (B z).length ≤ b)
    (arity : ∀ z, ∀ L ∈ B z, L.length ≤ a+1)
    (exposed : ∀ e, P e → avoids Q e → ∀ f, Q f → sub e f →
      ∀ z, f z → ¬e z → ∃ L ∈ B z, sub e (pts L))
    (N : V → List V) {u : Nat} (bound : ∀ v, (N v).length ≤ u)
    (self : ∀ v, v ∈ N v)
    (edge : ∀ E, localEdges P A E → ∀ x, E x → ∀ y, E y → y ∈ N x)
    (nd : M.Nodup)
    (rows : ∀ X ∈ M, NetDelta.inside (avoids P) A X ∧ shore (avoids Q) A (pts J) X)
    (full : closed (localEdges P A) F [])
    (complete : ∀ Y, maximal (avoids (localEdges P A)) Y → Y ∈ F)
    (t : Nat) :
    let k := 2^(a*(u*u))-1
    ∃ w ≤ J.length * (b * (a+1)), (k+1)^t * M.length ≤ k^t * F.length +
      (k+1)^t * 2^(depth t a (u*u) a w + w) := by
  let positions := fun z => (B z).flatMap id
  have small : ∀ z, (positions z).length ≤ b * (a+1) :=
    fun z => Nat.le_trans (upper id (arity z)) (Nat.mul_le_mul_right _ (cap z))
  have mask : masks P Q positions := by
    intro e h free f g s z hz ne
    obtain ⟨L,l,r⟩ := exposed e h free f g s z hz ne
    exact fun x hx => List.mem_flatMap.mpr ⟨L,l,r x hx⟩
  have mem (Y) (y : Y ∈ M.map (extendOutside A)) :
      maximal (avoids (localEdges P A)) Y ∧ maximal (avoids (traces Q A J)) Y := by
    obtain ⟨X,h,rfl⟩ := List.mem_map.mp y
    exact both (rows X h).1 (rows X h).2 sep
  have distinctRows : (M.map (extendOutside A)).Nodup := by
    clear mem
    induction M with
    | nil => simp
    | cons X L ih =>
      obtain ⟨n,d⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih d (fun Y h => rows Y (by simp [h]))⟩
      intro h
      obtain ⟨Y,g,e⟩ := List.mem_map.mp h
      have eq := inject (rows Y (by simp [g])).1.1.2 (rows X (by simp)).1.1.2 e
      exact n (eq ▸ g)
  have z := count (fromLists (a:=a) N bound self edge) all (cover (J:=J) feas mask)
    (fun Y h => (mem Y h).2) (traceRank feas ranked) full distinctRows
    (fun {_} h => complete _ (mem _ h).1) t
  rw [List.length_map] at z
  exact ⟨_,size J positions small,z⟩

end MaskedTree
