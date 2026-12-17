import Std

/- Pack private witnesses of a minimal transversal. A is the available
   independent side and L lists the still active transversal vertices. -/
namespace EditPacking
open Classical
noncomputable section
variable {V U : Type} {L : List V} {d r : Nat}

def pick (L : List V) (p : V → Prop) := L.filter (fun v => decide (p v))

theorem picked {p : V → Prop} {v : V} : v ∈ pick L p ↔ v ∈ L ∧ p v := by
  simp [pick]

theorem distinct {p : V → Prop} (h : L.Nodup) : (pick L p).Nodup :=
  List.Pairwise.filter _ h

theorem split (L : List V) (p : V → Prop) :
    L.length = (pick L p).length + (pick L fun x => ¬p x).length := by
  induction L with
  | nil => simp [pick]
  | cons a t ih =>
    by_cases h : p a <;> simp [pick,h] at * <;> omega

theorem size {R : List V} (h : L.Nodup) (s : ∀ v ∈ L, v ∈ R) :
    L.length ≤ R.length := by
  induction L generalizing R with
  | nil => simp
  | cons a t ih =>
    obtain ⟨n,b⟩ := List.nodup_cons.mp h
    have m := s a (by simp)
    have w := ih (R:=R.erase a) b (fun v hv =>
      (List.mem_erase_of_ne (show v ≠ a from fun z => n (z ▸ hv))).mpr
        (s _ (by simp [hv])))
    rw [List.length_erase_of_mem m] at w
    have := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

theorem upper (f : V → List U) (b : ∀ x ∈ L, (f x).length ≤ d) :
    (L.flatMap f).length ≤ L.length * d := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have w := ih (fun x hx => b x (by simp [hx]))
    have := b a (by simp)
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem charge (f : V → List U) (R : List U) (h : L.Nodup)
    (a : ∀ x ∈ L, d ≤ (f x).length ∧ (f x).Nodup)
    (b : ∀ x ∈ L, ∀ y ∈ f x, y ∈ R)
    (u : ∀ x ∈ L, ∀ z ∈ L, ∀ y ∈ f x, y ∈ f z → x = z) :
    L.length * d ≤ R.length := by
  induction L generalizing R with
  | nil => simp
  | cons x t ih =>
    obtain ⟨n,p⟩ := List.nodup_cons.mp h
    have m : x ∈ x :: t := by simp
    have k := Nat.le_trans (a x m).1 (size (R:=pick R (fun y => y ∈ f x))
      (a x m).2 (fun y hy => picked.mpr ⟨b x m y hy,hy⟩))
    have w := ih (pick R (fun y => y ∉ f x)) p
      (fun z hz => a z (by simp [hz]))
      (fun z hz y hy => picked.mpr ⟨b z (by simp [hz]) y hy,
        fun e => n ((u z (by simp [hz]) x m y hy e) ▸ hz)⟩)
      (fun z hz v hv => u z (by simp [hz]) v (by simp [hv]))
    have := split R (fun y => y ∈ f x)
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem least (L : List V) (f : V → Nat) (ne : L ≠ []) :
    ∃ x ∈ L, ∀ z ∈ L, f x ≤ f z := by
  induction L with
  | nil => contradiction
  | cons x t ih =>
    by_cases b : ∀ z ∈ t, f x ≤ f z
    · exact ⟨x,by simp,by simpa using b⟩
    have nt : t ≠ [] := by intro e; simp [e] at b
    obtain ⟨z,m,h⟩ := ih nt
    have k : f z ≤ f x := Nat.le_of_not_lt fun s => b (fun y q => Nat.le_trans (Nat.le_of_lt s) (h y q))
    exact ⟨z,by simp [m],by simpa [k] using h⟩

variable (H : List (List V)) (A : V → Prop)
def neighborhood (x : V) := pick H (fun e => x ∈ e)
def rows (x : V) := pick H (fun e => x ∈ e ∧ ∀ v ∈ e, v = x ∨ A v)
def remove (x : V) (v : V) := A v ∧ v ∉ (rows H A x).flatten
def near (e : List V) := (e.flatMap (neighborhood H)).flatten
def valid (L : List V) :=
  (∀ e ∈ H, ¬∀ v ∈ e, A v) ∧ (∀ x ∈ L, ¬A x) ∧
  ∀ x ∈ L, ∃ e, e ∈ rows H A x
def induced (M : List (List V)) :=
  (∀ e ∈ M, e ∈ H) ∧ M.Pairwise (fun e f => ∀ v ∈ e, v ∉ f) ∧
  ∀ e ∈ H, (∀ v ∈ e, v ∈ M.flatten) → e ∈ M
variable {H A} {x : V} {e : List V}

theorem flattenBound {M : List (List V)} (h : ∀ e ∈ M, e.length ≤ r) :
    M.flatten.length ≤ M.length * r := by
  simpa [List.flatMap_def] using upper id h

theorem close (b : ∀ e ∈ H, e.length ≤ r)
    (g : ∀ v, (neighborhood H v).length ≤ d) (a : e ∈ H) :
    (near H e).length ≤ r * d * r := by
  apply Nat.le_trans (flattenBound (r:=r) ?_)
  · exact Nat.mul_le_mul_right _ (Nat.le_trans (upper _ (fun v _ => g v))
      (Nat.mul_le_mul_right d (b e a)))
  intro f hf
  obtain ⟨v,_,h⟩ := List.mem_flatMap.mp hf
  exact b f (picked.mp h).1

theorem touches {v z : V} {f : List V} (h : f ∈ H) (a : v ∈ e)
    (b : v ∈ f) (c : z ∈ f) : z ∈ near H e :=
  List.mem_flatten.mpr ⟨f,List.mem_flatMap.mpr ⟨v,a,picked.mpr ⟨h,b⟩⟩,c⟩

theorem spent (b : ∀ e ∈ H, e.length ≤ r) (g : ∀ v, (neighborhood H v).length ≤ d)
    (nd : H.Nodup) (ok : valid H A L) (m : x ∈ L)
    (low : ∀ z ∈ L, (rows H A x).length ≤ (rows H A z).length)
    {Z : List V} (p : Z.Nodup) (bad : ∀ z ∈ Z, z ∈ L ∧ ¬∃ e, e ∈ rows H (remove H A x) z) :
    Z.length ≤ r * d := by
  let T := (rows H A x).flatten
  have w : T.length ≤ (rows H A x).length * r :=
    flattenBound (fun e a => b e (picked.mp a).1)
  obtain ⟨_,u⟩ := ok.2.2 x m
  apply Nat.le_of_mul_le_mul_left _ (List.length_pos_of_mem u)
  rw [Nat.mul_comm _ Z.length,← Nat.mul_assoc]
  refine Nat.le_trans (charge (rows H A) (T.flatMap (neighborhood H)) p ?_ ?_ ?_)
    (Nat.le_trans (upper _ (fun v _ => g v)) (Nat.mul_le_mul_right d w))
  · exact fun z hz => ⟨low z (bad z hz).1,distinct nd⟩
  · intro z hz f hf
    obtain ⟨a,t,h⟩ := picked.mp hf
    apply Classical.byContradiction
    intro n
    apply (bad z hz).2
    refine ⟨f,picked.mpr ⟨a,t,fun v hv => ?_⟩⟩
    exact (h v hv).imp_right fun av => ⟨av,fun vt => n
      (List.mem_flatMap.mpr ⟨v,vt,picked.mpr ⟨a,hv⟩⟩)⟩
  intro z hz y _ f hf hy
  exact ((picked.mp hy).2.2 z (picked.mp hf).2.1).resolve_right (ok.2.1 z (bad z hz).1)

def supported (A : V → Prop) (L : List V) (M : List (List V)) :=
  ∀ v ∈ M.flatten, v ∈ L ∨ A v

theorem extend {M : List (List V)}
    (ant : ∀ f ∈ H, ∀ e ∈ H, (∀ v ∈ f, v ∈ e) → f = e) (ok : valid H A L) (a : e ∈ rows H A x)
    (p : induced H M) (s : supported (remove H A x) L M)
    (far : ∀ z ∈ L, z ∉ near H e) : induced H (e :: M) := by
  obtain ⟨he,xe,ea⟩ := picked.mp a
  have atx (v) (hv : v ∈ e) : v ∈ (rows H A x).flatten :=
    List.mem_flatten.mpr ⟨e,a,hv⟩
  have sep (v) (hv : v ∈ e) (t : v ∈ M.flatten) : False := by
    rcases s v t with h|h
    · exact far v h (touches he hv hv hv)
    exact h.2 (atx _ hv)
  refine ⟨?_,List.pairwise_cons.mpr ⟨fun f hf v hv t =>
    sep v hv (List.mem_flatten.mpr ⟨f,hf,t⟩),p.2.1⟩,?_⟩
  · intro f hf
    exact (List.mem_cons.mp hf).elim (fun h => h ▸ he) (p.1 f)
  intro f hf u
  have cover (v) (h : v ∈ f) : v ∈ e ∨ v ∈ M.flatten := by
    simpa using u v h
  by_cases meet : ∃ v ∈ f, v ∈ e
  · obtain ⟨v,hv,ve⟩ := meet
    have k (z) (hz : z ∈ f) (t : z ∈ M.flatten) : remove H A x z :=
      (s z t).resolve_left (fun l => far z l (touches hf ve hv hz))
    have b (z) (hz : z ∈ f) : z = x ∨ A z :=
      (cover z hz).elim (ea z) (fun t => .inr (k z hz t).1)
    have xf : x ∈ f := Classical.byContradiction fun n =>
      ok.1 f hf (fun z hz => (b z hz).resolve_left (fun q => n (q ▸ hz)))
    have w : f ∈ rows H A x := picked.mpr ⟨hf,xf,b⟩
    have eq : f = e := by
      -- If the selected edges are incomparable, containment forces equality.
      exact ant f hf e he fun z hz => (cover z hz).resolve_right (fun t =>
        (k z hz t).2 (List.mem_flatten.mpr ⟨f,w,hz⟩))
    exact List.mem_cons.mpr (.inl eq)
  exact List.mem_cons.mpr (.inr (p.2.2 _ hf (fun v hv =>
    (cover v hv).resolve_left (fun h => meet ⟨v,hv,h⟩))))

theorem packing (b : ∀ e ∈ H, e.length ≤ r) (g : ∀ v, (neighborhood H v).length ≤ d)
    (nd : H.Nodup) (ant : ∀ f ∈ H, ∀ e ∈ H, (∀ v ∈ f, v ∈ e) → f = e)
    (ok : valid H A L) (dl : L.Nodup) :
    ∃ M, induced H M ∧ supported A L M ∧
      L.length ≤ M.length * (r * d * r + r * d) := by
  suffices aux : ∀ n, ∀ A L, L.length ≤ n → valid H A L → L.Nodup →
      ∃ M, induced H M ∧ supported A L M ∧
        L.length ≤ M.length * (r * d * r + r * d) from aux _ A L (Nat.le_refl _) ok dl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B T budget active nodup
    by_cases empty : T = []
    · refine ⟨[],⟨by simp,by simp,fun f hf t => ?_⟩,by simp [supported],by simp [empty]⟩
      exact (active.1 f hf (fun v hv => False.elim (by simpa using t v hv))).elim
    obtain ⟨y,m,low⟩ := least T (fun z => (rows H B z).length) empty
    obtain ⟨a,h⟩ := active.2.2 y m
    have ha := (picked.mp h).1
    have ya := (picked.mp h).2.1
    let far := fun z => z ∉ near H a
    let U := pick T far
    let live := fun z => ∃ f, f ∈ rows H (remove H B y) z
    let J := pick U live
    have small : (pick T fun z => ¬far z).length ≤ r * d * r :=
      Nat.le_trans (size (distinct nodup) (fun z hz => Classical.byContradiction
        (picked.mp hz).2)) (close b g ha)
    have gone : (pick U fun z => ¬live z).length ≤ r * d :=
      spent b g nd active m low (distinct (distinct nodup))
        (fun z hz => ⟨(picked.mp (picked.mp hz).1).1,(picked.mp hz).2⟩)
    have strict : 0 < (pick T fun z => ¬far z).length :=
      List.length_pos_of_mem (picked.mpr ⟨m,fun t => t (touches ha ya ya ya)⟩)
    have count : J.length < T.length ∧ T.length ≤ J.length + (r * d * r + r * d) := by
      have l := split T far
      have k := split U live
      unfold J
      change T.length = U.length + _ at l
      omega
    have sub (z) (hz : z ∈ J) : z ∈ T ∧ far z := picked.mp (picked.mp hz).1
    have next : valid H (remove H B y) J :=
      ⟨fun f hf t => active.1 f hf (fun v hv => (t v hv).1),
        fun z hz t => active.2.1 z (sub z hz).1 t.1,fun z hz => (picked.mp hz).2⟩
    obtain ⟨M,p,s,k⟩ := ih J.length (by omega) _ _ (Nat.le_refl _) next
      (distinct (distinct nodup))
    have old : valid H B J :=
      ⟨active.1,fun z hz => active.2.1 z (sub z hz).1,
        fun z hz => active.2.2 z (sub z hz).1⟩
    refine ⟨a::M,extend ant old h p s (fun z hz => (sub z hz).2),?_,?_⟩
    · intro v hv
      simp only [List.flatten_cons,List.mem_append] at hv
      rcases hv with q|q
      · exact ((picked.mp h).2.2 v q).imp_left (fun e : v = y => e.symm ▸ m)
      exact (s v q).imp (fun l => (sub v l).1) (fun t => t.1)
    rw [List.length_cons,Nat.succ_mul]
    omega

def hits (H : List (List V)) (C : V → Prop) := ∀ e ∈ H, ∃ v ∈ e, C v

theorem transversal (b : ∀ e ∈ H, e.length ≤ r) (g : ∀ v, (neighborhood H v).length ≤ d)
    (nd : H.Nodup) (ant : ∀ f ∈ H, ∀ e ∈ H, (∀ v ∈ f, v ∈ e) → f = e)
    (dl : L.Nodup) (t : hits H (fun v => v ∈ L))
    (minimal : ∀ x ∈ L, ¬hits H (fun v => v ∈ L ∧ v ≠ x)) :
    ∃ M, induced H M ∧ L.length ≤ M.length * (r * d * r + r * d) := by
  have validL : valid H (fun v => v ∉ L) L := by
    refine ⟨?_,fun _ hx h => h hx,?_⟩
    · intro e he k
      obtain ⟨v,hv,w⟩ := t e he
      exact k v hv w
    intro x hx
    apply Classical.byContradiction
    intro n
    apply minimal x hx
    intro e he
    apply Classical.byContradiction
    intro no
    obtain ⟨v,hv,w⟩ := t e he
    have eq : v = x := Classical.byContradiction fun h => no ⟨v,hv,w,h⟩
    exact n ⟨e,picked.mpr ⟨he,eq ▸ hv,fun z hz =>
      or_iff_not_imp_left.mpr fun h a => no ⟨z,hz,a,h⟩⟩⟩
  obtain ⟨M,p,_,k⟩ := packing b g nd ant validL dl
  exact ⟨M,p,k⟩
end
end EditPacking
