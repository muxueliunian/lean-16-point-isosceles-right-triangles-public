import Hand16.Force

/-! Section 8. Count hits at the four outside centres on the two twelve-point
sets by overlapping each set with a translated copy of its rotation.
Coordinates for the centres are doubled, while the shifts are integral. -/
namespace Triangles16.Parity
open Triangles16.Hand Finset

namespace Overlap
variable {L : Shape} {z : Z}

/-- Doubled centre of the quarter-turn x ↦ 1 + ix + h. -/
def spot (h : Z) : Z := (1 + h.1 - h.2, 1 + h.1 + h.2)

def shift (z : Z) : Z := ((z.1 + z.2) / 2 - 1, (z.2 - z.1) / 2)

def moved (h x : Z) : Z := (1 - x.2 + h.1, x.1 + h.2)

/-- Count the points sent into L. The map is injective. -/
def overlap (L : Shape) (h : Z) : ℕ := (L.filter fun x => moved h x ∈ L).card

theorem spot_shift (x y : Z) : spot (shift (mid x y)) = mid x y := by
  apply Prod.ext <;> simp only [mid, spot, shift] <;> omega

theorem shift_spot (h : Z) : shift (spot h) = h := by
  apply Prod.ext <;> simp only [spot, shift] <;> omega

theorem mid_eq_iff (x y h : Z) : mid x y = spot h ↔ moved h x = y := by
  simp only [mid, spot, moved, Prod.ext_iff]
  omega

theorem mult_spot (L : Shape) (h : Z) : mult L (spot h) = overlap L h := by
  unfold mult overlap
  symm
  refine card_bij (fun x _ => (x,moved h x)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨p,q⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mk_mem_product p q,(mid_eq_iff _ _ _).mpr rfl⟩
  · intro x _ y _ e
    exact congrArg Prod.fst e
  · rintro ⟨x,y⟩ m
    obtain ⟨p,q⟩ := mem_filter.mp m
    change mid x y = spot h at q
    obtain ⟨hx,hy⟩ := mem_product.mp p
    obtain rfl := (mid_eq_iff _ _ _).mp q
    exact ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩

def small : Shape := insert (0,0) corners
def topSpots : Shape := small.image spot

/-- The four positions of the central unit square belong to both sets. -/
def core : Shape := {(0,0),(1,0),(0,1),(1,1)}

def Far (h : Z) : Prop :=
  2 ≤ h.1 ∨ h.1 ≤ -2 ∨ 2 ≤ h.2 ∨ h.2 ≤ -2

/-- A shift within one row and one column either belongs to the five
listed shifts, or its centre is already in the central unit square. -/
theorem near (h : Z) (close : ¬ Far h) :
    h ∈ small ∨ ∃ p ∈ core, dbl p = spot h := by
  by_cases hit : h ∈ small
  · exact .inl hit
  unfold Far at close
  simp only [small,corners,mem_insert,mem_singleton,Prod.ext_iff] at hit
  refine .inr ⟨((1+h.1-h.2)/2,(1+h.1+h.2)/2),?_,?_⟩
  · simp only [core,mem_insert,mem_singleton,Prod.ext_iff]
    omega
  · apply Prod.ext <;> simp only [dbl,spot] <;> omega

theorem outside {r : ℕ} (included : core ⊆ L)
    (check : ∀ h, Far h → overlap L h ≤ r)
    (hz : z ∈ locations L) (away : z ∉ topSpots) : mult L z ≤ r := by
  obtain ⟨m,forbid⟩ := mem_sdiff.mp hz
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp m
  let h := shift (mid x y)
  have e : spot h = mid x y := spot_shift x y
  have far : Far h := by
    by_contra close
    rcases near h close with hit|⟨p,hp,t⟩
    · exact away (mem_image.mpr ⟨_,hit,e⟩)
    exact forbid (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨p,included hp,t.trans e⟩)))
  exact (congrArg (mult L) e.symm).le.trans ((mult_spot L h).le.trans (check h far))

theorem moved_inj (h : Z) : Function.Injective (moved h) := by
  intro x y e
  simp only [moved,Prod.mk.injEq] at e
  apply Prod.ext <;> omega

def line (d : Z → ℤ) (t : ℤ) := N12.filter fun x => d x = t

def lengths (d : Z → ℤ) := [-1,0,1,2].map (fun t => (line d t).card)

theorem columns : lengths Prod.fst = [2,4,4,2] := by decide +kernel
theorem rows : lengths Prod.snd = [2,4,4,2] := by decide +kernel
theorem rotate_N : N12.image (moved (0,0)) = N12 := by decide +kernel

theorem rot_mem {x : Z} (m : x ∈ N12) : moved (0,0) x ∈ N12 := by
  exact (show moved (0,0) x ∈ N12.image (moved (0,0)) from mem_image_of_mem _ m)
    |> fun h => by rwa [rotate_N] at h

/-- For a shift across at least two rows, every overlap either starts
in one boundary row or ends in the opposite boundary row. The same
argument applies to columns. Both maps used in the count are injective. -/
theorem two_lines (h : Z) (d : Z → ℤ) (a b : ℤ)
    (cover : ∀ x ∈ N12, moved h x ∈ N12 → d (moved (0,0) x) = a ∨ d (moved h x) = b) :
    overlap N12 h ≤ (line d a).card + (line d b).card := by
  let E := N12.filter fun x => moved h x ∈ N12
  let first := fun x => d (moved (0,0) x) = a
  change E.card ≤ _
  rw [← card_filter_add_card_filter_not (s := E) first]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn (moved (0,0)) _ (moved_inj _).injOn
    intro x m
    obtain ⟨p,q⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨rot_mem (mem_filter.mp p).1,q⟩
  · apply card_le_card_of_injOn (moved h) _ (moved_inj _).injOn
    intro x m
    obtain ⟨p,q⟩ := mem_filter.mp m
    obtain ⟨s,t⟩ := mem_filter.mp p
    exact mem_filter.mpr ⟨t,(cover x s t).resolve_left q⟩

theorem along (h : Z) (d : Z → ℤ) (t : ℤ)
    (extent : ∀ p ∈ N12, -1 ≤ d p ∧ d p ≤ 2)
    (sizes : lengths d = [2,4,4,2])
    (move : ∀ p, d (moved h p) = d (moved (0,0) p) + t)
    (large : 2 ≤ t ∨ t ≤ -2) : overlap N12 h ≤ 4 := by
  have smallL : (line d (-1)).card = 2 :=
    congrArg (fun ns : List ℕ => ns.headD 0) sizes
  have smallR : (line d 2).card = 2 :=
    congrArg (fun ns : List ℕ => ns.getD 3 0) sizes
  rcases large with pos | neg
  · refine (two_lines h d (-1) 2 ?_).trans (by rw [smallL,smallR])
    intro x hx endm
    have := extent _ (rot_mem hx)
    have := extent _ endm
    have := move x
    omega
  · refine (two_lines h d 2 (-1) ?_).trans (by rw [smallL,smallR])
    intro x hx endm
    have := extent _ (rot_mem hx)
    have := extent _ endm
    have := move x
    omega

/-- This holds for every integral translation with a large coordinate. -/
theorem N_translation (h : Z) (far : Far h) : overlap N12 h ≤ 4 := by
  have x := along h Prod.fst h.1 (by decide +kernel) columns
    (by intro p; simp only [moved,add_zero])
  have y := along h Prod.snd h.2 (by decide +kernel) rows
    (by intro p; simp only [moved,add_zero])
  rcases far with a|a|a|a
  · exact x (.inl a)
  · exact x (.inr a)
  · exact y (.inl a)
  · exact y (.inr a)

theorem replacement : M12 = insert (-1,-1) (N12.erase (1,2)) := by decide +kernel

/-- Replacing one point can add at most one new departure and one new
arrival. This argument works for all shifts, including the central five. -/
theorem change_one (h : Z) : overlap M12 h ≤ overlap N12 h + 2 := by
  let p : Z := (-1,-1)
  let q : Z := (p.2-h.2, 1+h.1-p.1)
  let E := N12.filter fun x => moved h x ∈ N12
  have inN {x : Z} (m : x ∈ M12) : x = p ∨ x ∈ N12 := by
    rw [replacement] at m
    exact (mem_insert.mp m).imp_right fun r => (mem_erase.mp r).2
  have sub : (M12.filter fun x => moved h x ∈ M12) ⊆ insert p (insert q E) := by
    intro x m
    obtain ⟨a,b⟩ := mem_filter.mp m
    rcases inN a with e|old
    · exact mem_insert.mpr (.inl e)
    refine mem_insert.mpr (.inr (mem_insert.mpr ?_))
    rcases inN b with e|target
    · left
      simp only [moved,Prod.ext_iff] at e
      apply Prod.ext <;> simp only [q] <;> omega
    exact .inr (mem_filter.mpr ⟨old,target⟩)
  refine (card_le_card sub).trans ?_
  change _ ≤ E.card + 2
  have := card_insert_le p (insert q E)
  have := card_insert_le q E
  omega

theorem M_translation (h : Z) (far : Far h) : overlap M12 h ≤ 6 :=
  (change_one h).trans (Nat.add_le_add_right (N_translation h far) 2)

theorem M_far (hz : z ∈ locations M12) (away : z ∉ topSpots) : mult M12 z ≤ 6 :=
  outside (by decide +kernel) M_translation hz away

theorem N_far (hz : z ∈ locations N12) (away : z ∉ topSpots) : mult N12 z ≤ 4 :=
  outside (by decide +kernel) N_translation hz away

set_option maxHeartbeats 6000000

def central (L : Shape) : List ℕ :=
  [(0,0),(1,1),(1,-1),(-1,1),(-1,-1)].map (overlap L)

theorem M_central : central M12 = [10,5,6,7,8] := by decide +kernel
theorem N_central : central N12 = [12,7,7,7,7] := by decide +kernel

/-- Only the five central translations can contribute weight above the
threshold. Their excess is read directly from the row of overlaps. -/
theorem charge (L : Shape) (r : ℕ)
    (outside_bound : ∀ z ∈ locations L, z ∉ topSpots → mult L z ≤ r) :
    (∑ z ∈ locations L, (mult L z - r)) ≤ ((central L).map (· - r)).sum := by
  calc
    _ ≤ ∑ z ∈ topSpots, (mult L z - r) := by
      have eq : (∑ z ∈ locations L ∩ topSpots, (mult L z - r)) =
          ∑ z ∈ locations L, (mult L z - r) := by
        apply sum_subset inter_subset_left
        intro x m hn
        exact Nat.sub_eq_zero_of_le (outside_bound x m fun a => hn (mem_inter.mpr ⟨m,a⟩))
      rw [← eq]
      exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => Nat.zero_le _
    _ = _ := by
      have inj : Set.InjOn spot (↑small) := by
        intro x _ y _ e
        simpa only [shift_spot] using congrArg shift e
      rw [topSpots,sum_image inj]
      simp only [mult_spot,small,corners]
      rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
        sum_insert (by decide),sum_singleton]
      simp [central]

theorem M_charge : bill M12 6 4 ≤ 82 := by
  have t := charge M12 6 (fun _ m o => M_far m o)
  rw [M_central] at t
  have excess : (∑ z ∈ locations M12, (mult M12 z - 6)) ≤ 7 := t.trans (by decide)
  have internal : inside M12 = 51 := by decide +kernel
  rw [bill,internal]
  omega

theorem N_charge : bill N12 7 4 ≤ 85 := by
  have t := charge N12 7 (fun _ m o => (N_far m o).trans (by decide))
  rw [N_central] at t
  have excess : (∑ z ∈ locations N12, (mult N12 z - 7)) ≤ 5 := t.trans (by decide)
  have internal : inside N12 = 52 := by decide +kernel
  rw [bill,internal]
  omega

theorem N_centre : spot (0,0) ∈ heavy N12 7 := by
  have cnt : overlap N12 (0,0) = 12 := congrArg (fun w : List ℕ => w.headD 0) N_central
  exact mem_filter.mpr ⟨by decide +kernel, by rw [mult_spot,cnt]; decide⟩

theorem N_corners : allowed N12 7 ⊆ topSpots := by
  intro z m
  obtain ⟨hz,hi⟩ := mem_filter.mp m
  by_contra out
  have := N_far hz out
  omega

end Overlap

open Overlap
variable {S C : Cloud}

theorem M12_bound (fit : Fits S M12) (s : Apart S C) (k : C.card = 4) :
    total S C ≤ 82 := by
  obtain ⟨e,eq⟩ := fit
  have a := s.map e
  rw [eq] at a
  have t := bill_bound a 6
  rw [card_map,k,← eq,total_map] at t
  exact t.trans M_charge

theorem N12_bound (fit : Fits S N12) (s : Apart S C) (k : C.card = 4) :
    total S C ≤ 85 := by
  obtain ⟨e,eq⟩ := fit
  have a := s.map e
  rw [eq] at a
  have t := bill_bound a 7
  rw [card_map,k,← eq,total_map] at t
  exact t.trans N_charge

/-- At equality the four centres, in doubled coordinates, are the
central point and three of the four corners. -/
theorem N12_forced (fit : Fits S N12) (s : Apart S C) (k : C.card = 4)
    (hi : 85 ≤ total S C) :
    ∃ A ∈ topSpots.powersetCard 4, spot (0,0) ∈ A ∧ Fits C A := by
  classical
  obtain ⟨e,eq⟩ := fit
  have a := s.map e
  rw [eq] at a
  obtain ⟨lb,ub⟩ := bill_tight a (r := 7) (by decide) (by
    rw [card_map,k,← eq,total_map]
    exact N_charge.trans hi)
  let f := e.thenMap double
  rw [map_map] at lb ub
  have fst : emb (spot (0,0)) ∈ C.map f.emb := lb (emb_mem.mpr N_centre)
  have sub : C.map f.emb ⊆ plane topSpots :=
    ub.trans ((map_subset_map (f := emb)).mpr N_corners)
  let A := topSpots.filter fun z => emb z ∈ C.map f.emb
  have rep : C.map f.emb = plane A := by
    ext p
    constructor
    · intro m
      obtain ⟨x,hx,rfl⟩ := mem_map.mp (sub m)
      exact emb_mem.mpr (mem_filter.mpr ⟨hx,m⟩)
    · intro m
      obtain ⟨x,hx,rfl⟩ := mem_map.mp m
      exact (mem_filter.mp hx).2
  have n := congrArg Finset.card rep
  rw [card_map,plane_card,k] at n
  rw [rep] at fst
  exact ⟨A,mem_powersetCard.mpr ⟨filter_subset _ _,n.symm⟩,emb_mem.mp fst,f,rep⟩

/-- Three of the four corners contain a pair of opposite corners.
The doubled positions lie on the two coordinate axes through (1,1). -/
theorem opposite_corners {A : Shape} (h : A ∈ topSpots.powersetCard 4) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x+y = spot (0,0) + spot (0,0) := by
  obtain ⟨sub,size⟩ := mem_powersetCard.mp h
  have one : (topSpots \ A).card = 1 := by
    rw [card_sdiff_of_subset sub,size]
    decide +kernel
  by_cases full : (-1,1) ∈ A ∧ (3,1) ∈ A
  · exact ⟨(-1,1),full.1,(3,1),full.2,by decide,by decide⟩
  have miss : ∃ x ∈ topSpots \ A, x.2 = 1 := by
    by_cases left : (-1,1) ∈ A
    · exact ⟨(3,1),mem_sdiff.mpr ⟨by decide,fun right => full ⟨left,right⟩⟩,rfl⟩
    exact ⟨(-1,1),mem_sdiff.mpr ⟨by decide,left⟩,rfl⟩
  obtain ⟨x,m,eq⟩ := miss
  have both {y : Z} (a : y ∈ topSpots) (diff : y.2 ≠ 1) : y ∈ A := by
    by_contra bad
    have t : 1 < (topSpots \ A).card := one_lt_card.mpr
      ⟨x,m,y,mem_sdiff.mpr ⟨a,bad⟩,fun e => diff (e ▸ eq)⟩
    omega
  exact ⟨(1,-1),both (by decide) (by decide),(1,3),both (by decide) (by decide),
    by decide,by decide⟩

/-- Recover the midpoint relation in the original real coordinates.
The squared distance identity is valid for reflected similarities too. -/
theorem midpoint_of_image {x y m : Point} (e : SimMap)
    (r : e.emb x + e.emb y = e.emb m + e.emb m) : x+y = m+m := by
  have dist (p q t : Point) :
      2*squaredDist p t + 2*squaredDist q t - squaredDist p q =
      ((p+q).1 - (t+t).1)^2 + ((p+q).2 - (t+t).2)^2 := by
    simp only [squaredDist,Prod.fst_add,Prod.snd_add]
    ring
  have image := dist (e.emb x) (e.emb y) (e.emb m)
  rw [r,sub_self,sub_self,e.dist,e.dist,e.dist] at image
  have scaled : e.scale * (2*squaredDist x m + 2*squaredDist y m - squaredDist x y) = 0 := by
    linarith only [image]
  have zero := (mul_eq_zero.mp scaled).resolve_left e.pos.ne'
  rw [dist] at zero
  apply Prod.ext
  · have z : ((x+y).1 - (m+m).1)^2 = 0 := by
      linarith only [zero,sq_nonneg ((x+y).1 - (m+m).1),sq_nonneg ((x+y).2 - (m+m).2)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
  · have z : ((x+y).2 - (m+m).2)^2 = 0 := by
      linarith only [zero,sq_nonneg ((x+y).1 - (m+m).1),sq_nonneg ((x+y).2 - (m+m).2)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)

theorem N12_collinear (fit : Fits S N12) (s : Apart S C) (k : C.card = 4)
    (hi : 85 ≤ total S C) : ∃ x ∈ C, ∃ y ∈ C, ∃ m ∈ C, x ≠ y ∧ x+y = m+m := by
  obtain ⟨A,h,p,e,rep⟩ := N12_forced fit s k hi
  obtain ⟨a,ha,b,hb,ab,sym⟩ := opposite_corners h
  have preimage (z : Z) (hz : z ∈ A) : ∃ x ∈ C, e.emb x = emb z :=
    mem_map.mp (by rw [rep]; exact emb_mem.mpr hz)
  obtain ⟨x,hx,u⟩ := preimage a ha
  obtain ⟨y,hy,v⟩ := preimage b hb
  obtain ⟨m,hm,w⟩ := preimage _ p
  refine ⟨x,hx,y,hy,m,hm,?_,midpoint_of_image e ?_⟩
  · rintro rfl
    exact ab (emb.injective (u.symm.trans v))
  · have add (r t : Z) : emb r + emb t = emb (r+t) := by
      apply Prod.ext <;> simp [emb_apply]
    rw [u,v,w,add,add,sym]

private theorem no_midpoint {x y m : Point} (mid : x+y = m+m) :
    ¬ IsRightIsosceles ({x,y,m} : Cloud) := by
  classical
  rintro ⟨n,a,b,c,eq,t⟩
  change Apex a b c at t
  obtain ⟨xy,xm,ym⟩ := card_triple_eq_three_iff.mp n
  obtain ⟨ab,ac,bc⟩ := apex_ne t
  have mem : m ∈ ({a,b,c} : Cloud) := by rw [← eq]; simp
  simp only [mem_insert,mem_singleton] at mem
  have f := congrArg (fun s : Cloud => ∑ r ∈ s, r) eq
  simp only [sum_insert (by simp [xy,xm] : x ∉ ({y,m} : Cloud)),
    sum_insert (by simp [ym] : y ∉ ({m} : Cloud)),
    sum_insert (by simp [ab,ac] : a ∉ ({b,c} : Cloud)),
    sum_insert (by simp [bc] : b ∉ ({c} : Cloud)),sum_singleton] at f
  rw [← add_assoc x y m,mid] at f
  have u := congrArg Prod.fst f
  have v := congrArg Prod.snd f
  simp only [Prod.fst_add,Prod.snd_add] at u v
  apply ab
  rcases apex_quarter t with r|r <;>
    have r1 := congrArg Prod.fst r <;>
    have r2 := congrArg Prod.snd r <;>
    simp only [quarter] at r1 r2 <;>
    rcases mem with rfl|rfl|rfl <;> apply Prod.ext <;> linarith only [u,v,r1,r2]

theorem N12_tight (fit : Fits S N12) (s : Apart S C) (k : C.card = 4)
    (hi : 85 ≤ total S C) : score C ≤ 3 := by
  classical
  obtain ⟨x,hx,y,hy,m,hm,ne,mid⟩ := N12_collinear fit s k hi
  have xm : x ≠ m := by
    rintro rfl
    exact ne (add_left_cancel mid.symm)
  have ym : y ≠ m := by
    rintro rfl
    exact ne (add_right_cancel mid)
  have triple : ({x,y,m} : Cloud) ∈ C.powersetCard 3 :=
    mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hx,hy,hm],
      card_triple_eq_three_iff.mpr ⟨ne,xm,ym⟩⟩
  have proper : faces C ⊂ C.powersetCard 3 := by
    refine ⟨filter_subset _ _,fun sub => ?_⟩
    exact no_midpoint mid (mem_faces.mp (sub triple)).2
  have lt := card_lt_card proper
  rw [card_powersetCard,k] at lt
  rw [score_eq]
  exact Nat.le_of_lt_succ lt

#print axioms M12_bound
#print axioms N12_bound
#print axioms N12_tight
end Triangles16.Parity
