import PartFaces
import FaceBarrier
import KeyedPort

/- A request names at most h colors that must occur in the witness.
   With at least r+h colors this is equivalent to requesting each
   h-subset of the missing colors once. -/
namespace PartGap
open DeltaFamily FaceCount Mass PartFaces
open scoped Classical
variable {V I : Type} {D : List V} {P : Family V} {r h : Nat} {c : V → I}
  {E X Y F W : SetOf V} {L H : List (SetOf V)} {J : List I}

def shows (c : V → I) (W : SetOf V) (J : List I) :=
  ∀ i ∈ J, ∃ z, W z ∧ c z = i

def graph (P : Family V) (D : List V) (r h : Nat) (c : V → I) :
    Keyed.Graph (SetOf V) (List I) (SetOf V) (SetOf V) :=
  ⟨fun X => P X ∧ num D X = r,fun _ J => J.length ≤ h,fun _ _ => 1,
   fun X J K W => sub X W ∧ shows c W J ∧ num D W = r+h ∧ K = W ∧ P W,
   fun W X => num D X = r ∧ sub X W⟩

abbrev live (P : Family V) (D : List V) (r h : Nat) (c : V → I) :=
  Keyed.live (graph P D r h c)

theorem edit : KeyedPort.Edit (graph P D r h c) (fun X => ¬sub E X) (sub E) where
  closed := fun _ _ _ _ _ _ f _ a b => f (comp b a.2)
  fresh := fun _ _ _ _ u w => comp (Classical.byContradiction u) w.1

def gain (P : Family V) (D : List V) (r h : Nat) (c : V → I) (E : SetOf V) :=
  ∃ X, ¬sub E X ∧ live P D r h c X ∧ ¬live (old P E) D r h c X

theorem ask (a : live P D r h c X) (len : J.length ≤ h) :
    ∃ W, sub X W ∧ P W ∧ num D W = r+h ∧ shows c W J ∧
      ∀ Y, num D Y = r → sub Y W → live P D r h c Y := by
  obtain ⟨_,⟨W,w,m⟩⟩ := Part.get (Nat.lt_succ_self 0) ((Keyed.greatest _ a).2 J len)
  exact ⟨W,w.1,w.2.2.2.2,w.2.2.1,w.2.1,fun _ n u => m _ ⟨n,u⟩⟩

theorem lift (i : sub P Q) : sub (live P D r h c) (live Q D r h c) := by
  rintro X ⟨S,a,m⟩
  refine ⟨S,fun Y u => ⟨⟨i _ (a _ u).1.1,(a _ u).1.2⟩,fun j l =>
    BlockTools.mono ?_ ((a Y u).2 j l)⟩,m⟩
  rintro K ⟨W,⟨y,s,n,e,p⟩,f⟩
  exact ⟨W,⟨y,s,n,e,i _ p⟩,f⟩

def active (P : Family V) (D : List V) (r h : Nat) (c : V → I) (W : SetOf V) :=
  P W ∧ num D W = r+h ∧ ∀ Y, num D Y = r → sub Y W → live P D r h c Y

theorem direct (g : gain P D r h c E) :
    ∃ X W, ¬sub E X ∧ num D X = r ∧ ¬live (old P E) D r h c X ∧
      sub X W ∧ sub E W ∧ active P D r h c W := by
  apply Classical.byContradiction
  intro no
  obtain ⟨X,b,l,t⟩ := g
  let O := live (old P E) D r h c
  let S := fun Y => ¬sub E Y ∧ live P D r h c Y
  apply t
  refine ⟨S,?_,b,l⟩
  rintro Y ⟨d,v⟩
  by_cases m : O Y
  · have inc : sub O S := fun Z p =>
      ⟨(Keyed.greatest _ p).1.1.2,lift (fun _ z => z.1) Z p⟩
    exact Keyed.mono _ inc Y (Keyed.greatest Y m)
  have a := Keyed.greatest _ v
  refine ⟨⟨⟨a.1.1,d⟩,a.1.2⟩,fun J k => ?_⟩
  obtain ⟨U,f,p,n,s,y⟩ := ask v (J:=J) k
  have o : ¬sub E U := fun e => no ⟨Y,U,d,a.1.2,m,f,e,p,n,y⟩
  exact Part.one (v:=U) ⟨U,⟨f,s,n,rfl,p,o⟩,fun Z z => ⟨fun q => o (comp q z.2),y _ z.1 z.2⟩⟩

theorem forbid (short : ∀ F ∈ L, ¬full c F) :
    ∃ J : List I, J.length = L.length ∧ ∀ F ∈ L, ¬shows c F J := by
  induction L with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons F L ih =>
    obtain ⟨i,n⟩ := Classical.not_forall.mp (short F (by simp))
    obtain ⟨J,e,m⟩ := ih (fun G g => short _ (by simp [g]))
    refine ⟨i::J,by simp [e],?_⟩
    intro G g q
    rcases List.mem_cons.mp g with rfl|u
    · exact n (q i (by simp))
    exact m _ u (fun j l => q _ (by simp [l]))

/-- H lists full births, L lists short births. Hit the full ones and
    some short ones with object vertices. Exclude the remaining short
    ones by one simultaneous color request. -/
theorem cover (d : Ground D) (her : hereditary P) (pos : 0 < h)
    (fac : ∀ F, birth P E F ↔ F ∈ H ∨ F ∈ L)
    (yes : ∀ F ∈ H, full c F) (no : ∀ F ∈ L, ¬full c F)
    (few : num D E + H.length ≤ r) (budget : num D E + H.length + L.length ≤ r+h)
    {W : SetOf V} (a : active P D r h c W) (e : sub E W) :
    ∃ F, birth P E F ∧ sub W F ∧ full c F := by
  obtain ⟨m,i⟩ := NetDelta.complete her d.all a.1
  let F := PrefixEnum.greedy P D W
  have b : birth P E F := birthIff.mpr ⟨m,comp e i⟩
  rcases (fac _).mp b with u|u
  · exact ⟨F,b,i,yes _ u⟩
  let k := r - (num D E + H.length)
  let A := H ++ (L.erase F).take k
  let B := F :: (L.erase F).drop k
  have split (G) : birth P E G ↔ G ∈ A ∨ G ∈ B := by
    rw [fac]
    have p : (L.erase F).take k ++ (L.erase F).drop k = L.erase F := List.take_append_drop k _
    have q : G ∈ L ↔ G = F ∨ G ∈ (L.erase F).take k ∨ G ∈ (L.erase F).drop k := by
      rw [←List.mem_append,p]
      exact ⟨fun t => if z : G = F then .inl z else .inr ((List.mem_erase_of_ne z).mpr t),
        fun t => t.elim (fun z => z.symm ▸ u) List.mem_of_mem_erase⟩
    simp only [A,B,List.mem_append,List.mem_cons,q]
    simp only [or_assoc,or_comm,or_left_comm]
  have sl : ∀ G ∈ B, ¬full c G := by
    intro G g
    rcases List.mem_cons.mp g with rfl|j
    · exact no _ u
    exact no _ (List.mem_of_mem_erase (List.mem_of_mem_drop j))
  have len : A.length ≤ r - num D E := by
    simp only [A,k,List.length_append,List.length_take]
    omega
  obtain ⟨T,t,q,n,z⟩ := FaceBarrier.hit d e A
  have size := a.2.1
  obtain ⟨X,j,y,l⟩ := fill d q (r:=r) (by omega) (by omega)
  obtain ⟨J,jl,f⟩ := forbid sl
  have lim : J.length ≤ h := by
    rw [jl]
    simp only [B,k,List.length_cons,List.length_drop,List.length_erase_of_mem u]
    omega
  obtain ⟨U,o,p,v,s,g⟩ := ask (a.2.2 X l y) lim
  have old (G) (gb : birth P E G) (gu : sub U G) : sub W G := by
    rcases (split _).mp gb with w|w
    · exact z G w (comp j (comp o gu))
    exact (f _ w (fun j l => (s j l).elim fun x m => ⟨x,gu _ m.1,m.2⟩)).elim
  have miss : ¬sub U F := fun g => f F (List.mem_cons_self ..)
    (fun j l => (s j l).elim fun x m => ⟨x,g _ m.1,m.2⟩)
  have dec : num (H++L) (sub U) + 1 ≤ num (H++L) (sub W) :=
    Mass.strict (List.mem_append.mpr (.inr u)) i miss
      (fun G w => old G ((fac _).mpr (List.mem_append.mp w)))
  obtain ⟨G,gb,gu,gf⟩ := cover d her pos fac yes no few budget
    (W:=U) ⟨p,v,g⟩ (comp t (comp j o))
  exact ⟨G,gb,old _ gb gu,gf⟩
termination_by num (H++L) (sub W)

theorem collect (d : Ground D) (x : sub X F) (J : List I) (f : shows c F J) :
    ∃ T, sub X T ∧ sub T F ∧ num D T ≤ num D X + J.length ∧ shows c T J := by
  induction J with
  | nil => exact ⟨X,reflSub _,x,by simp,by simp [shows]⟩
  | cons i l ih =>
    obtain ⟨T,a,b,n,g⟩ := ih (fun _ q => f _ (List.mem_cons_of_mem i q))
    obtain ⟨v,m,k⟩ := f i (by simp)
    refine ⟨put T v,fun _ p => .inl (a _ p),fun _ p =>
      p.elim (b _) (fun e => e.symm ▸ m),?_,?_⟩
    · have q := Mass.union D (P:=put T v) (Q:=T) (R:=fun y => y=v) (fun _ _ t => t)
      have t := Mass.solo (P:=fun y => y=v) d.nd (x:=v) (fun _ _ e => e)
      rw [List.length_cons]
      omega
    intro j u
    rcases List.mem_cons.mp u with rfl|z
    · exact ⟨v,.inr rfl,k⟩
    obtain ⟨w,p,q⟩ := g j z
    exact ⟨w,.inl p,q⟩

theorem block (d : Ground D) (her : hereditary P) (p : P F)
    (f : full c F) (sz : r+h ≤ num D F) (x : sub X F) (n : num D X = r) :
    live P D r h c X := by
  refine ⟨fun Y => sub Y F ∧ num D Y = r,?_,x,n⟩
  rintro Y ⟨a,b⟩
  refine ⟨⟨her _ _ a p,b⟩,fun J k => ?_⟩
  change J.length ≤ h at k
  obtain ⟨T,v,w,l,g⟩ := collect d a J (fun i _ => f i)
  obtain ⟨U,i,j,m⟩ := fill d w (by omega) sz
  have s : shows c U J := fun y z => (g y z).elim fun t u => ⟨t,i _ u.1,u.2⟩
  exact Part.one (v:=U) ⟨U,⟨comp v i,s,m,rfl,her _ _ j p⟩,fun _ o => ⟨comp o.2 j,o.1⟩⟩

variable (d : Ground D) (her : hereditary P)
  (big : ∀ F, P F → full c F → r+h ≤ num D F)
  (proper : ∀ F, P F → rainbow c F) (safe : ∀ F, ¬loss P E F)
  (pos : 0 < h) (fac : ∀ F, birth P E F ↔ F ∈ H ∨ F ∈ L)
  (yes : ∀ F ∈ H, full c F) (no : ∀ F ∈ L, ¬full c F)
include d her big proper safe

theorem stable (b : birth P E F) (f : full c F) (x : sub X F)
    (o : ¬sub E X) (n : num D X = r) : live (old P E) D r h c X := by
  obtain ⟨a,m,v⟩ : ∃ a, E a ∧ ¬X a := Classical.byContradiction fun g =>
    o (fun z y => Classical.byContradiction fun u => g ⟨z,y,u⟩)
  obtain ⟨z,_,q,p⟩ := PartFaces.backup her proper b f safe m
  have u : full c (put (drop F a) z) := by
    intro i
    obtain ⟨w,g,j⟩ := f i
    by_cases t : w = a
    · exact ⟨z,.inr rfl,q.trans (t ▸ j)⟩
    exact ⟨w,.inl ⟨g,t⟩,j⟩
  exact block d (fun _ _ l t => ⟨her _ _ l t.1,fun y => t.2 (comp y l)⟩)
    p u (big _ p.1 u) (fun _ y => .inl ⟨x _ y,fun g => v (g ▸ y)⟩) n

include pos fac yes no

/-- A promotion needs a short birth, and either many full births
    or a larger total budget. No rank-gap restriction. -/
theorem dichotomy (g : gain P D r h c E) :
    1 ≤ L.length ∧ (r+1 ≤ num D E + H.length ∨
      r+h+1 ≤ num D E + H.length + L.length) := by
  obtain ⟨X,W,o,n,t,x,e,a⟩ := direct g
  have bad : ∀ F, birth P E F → sub W F → ¬full c F :=
    fun _ b i f => t (stable d her big proper safe b f (comp x i) o n)
  obtain ⟨m,i⟩ := NetDelta.complete her d.all a.1
  have b := birthIff.mpr ⟨m,comp e i⟩
  have l := ((fac _).mp b).resolve_left (fun j => bad _ b i (yes _ j))
  refine ⟨List.length_pos_of_mem l,?_⟩
  by_cases f : num D E + H.length ≤ r
  · by_cases v : num D E + H.length + L.length ≤ r+h
    · obtain ⟨F,u,w,k⟩ := cover d her pos fac yes no f v a e
      exact (bad _ u w k).elim
    omega
  omega

theorem frozen (b : num D E + H.length + L.length ≤ r+1) :
    ¬gain P D r h c E := by
  intro g
  have v := dichotomy d her big proper safe pos fac yes no g
  omega

theorem rigidity (g : gain P D r h c E) (gap : 2 ≤ h)
    (b : num D E + H.length + L.length = r+2) :
    L.length = 1 ∧ num D E + H.length = r+1 := by
  have v := dichotomy d her big proper safe pos fac yes no g
  omega

omit proper safe in
theorem fresh (b : num D E + H.length + L.length ≤ r+1)
    (x : sub E X) (n : num D X = r) :
    live P D r h c X ↔ ∃ F, birth P E F ∧ sub X F ∧ full c F := by
  refine ⟨fun l => ?_,fun ⟨_,o,i,f⟩ => block d her o.1.1 f (big _ o.1.1 f) i n⟩
  obtain ⟨U,i,p,q,_,v⟩ := ask l (J:=[]) (Nat.zero_le _)
  by_cases f : num D E + H.length ≤ r
  · obtain ⟨F,u,w,k⟩ := cover d her pos fac yes no f (by omega)
      (W:=U) ⟨p,q,v⟩ (comp x i)
    exact ⟨F,u,comp i w,k⟩
  obtain ⟨m,j⟩ := NetDelta.complete her d.all p
  have o := birthIff.mpr ⟨m,comp x (comp i j)⟩
  have y := ((fac _).mp o).resolve_right (fun z => by
    have t := List.length_pos_of_mem z
    omega)
  exact ⟨_,o,comp i j,yes _ y⟩

end PartGap
