import Triangles16.CoreCases

/-!
双锚反解。先把核相似到整数点集。在复平面上，设
a = u + m(v-u)/2，b = u + n(v-u)/2。
将全部点 z 送到 (z-a)(n-m)，则两个外点的像分别为
-m(b-a) 和 (2-m)(b-a)，完全消去了分母。
-/
namespace Triangles16.Cert
open Finset Witness

namespace DoubleFrame

def coeffs : List ZPoint := six (0,0) (1,0)

def sub (x y : ZPoint) : ZPoint := (x.1 - y.1, x.2 - y.2)

def mul (x y : ZPoint) : ZPoint :=
  (x.1 * y.1 - x.2 * y.2, x.2 * y.1 + x.1 * y.2)

def join (L : List ZPoint) (a b m n : ZPoint) : List ZPoint :=
  mul (sub (0,0) m) (sub b a) :: mul (sub (2,0) m) (sub b a) ::
    L.map fun z => mul (sub z a) (sub n m)

/-- 让两个锚点按两种次序出现，系数对只取一种次序。 -/
def frames (L : List ZPoint) : List (List ZPoint) :=
  L.flatMap fun a => L.flatMap fun b =>
    if a == b then [] else
    (pairs coeffs).map fun mn => join L a b mn.1 mn.2

noncomputable section

def diff (x y : Point) : Point := (x.1-y.1,x.2-y.2)

def prod (x y : Point) : Point :=
  (x.1*y.1 - x.2*y.2, x.2*y.1 + x.1*y.2)

def act (a d z : Point) : Point := prod (diff z a) d

private def pick (u v m : Point) : Point :=
  (u.1 + (prod m (diff v u)).1 / 2, u.2 + (prod m (diff v u)).2 / 2)

theorem embed_pair (x : ZPoint) : embed x = ((x.1 : ℝ),(x.2 : ℝ)) := rfl

theorem embed_sub (x y : ZPoint) : embed (sub x y) = diff (embed x) (embed y) := by
  apply Prod.ext <;> simp [embed_pair,sub,diff]

theorem embed_mul (x y : ZPoint) : embed (mul x y) = prod (embed x) (embed y) := by
  apply Prod.ext <;> simp [embed_pair,mul,prod]

private theorem coeff {u v a : Point} (h : a ∈ sixThirds u v) :
    ∃ m ∈ coeffs, a = pick u v (embed m) := by
  simp only [sixThirds,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨(0,2),by decide,?_⟩
    apply Prod.ext <;> norm_num [quarter,pick,prod,diff,embed_pair]
    ring
  · refine ⟨(0,-2),by decide,?_⟩
    apply Prod.ext <;> norm_num [clockwise,pick,prod,diff,embed_pair]
    ring
  · refine ⟨(2,-2),by decide,?_⟩
    apply Prod.ext <;> norm_num [quarter,pick,prod,diff,embed_pair] <;> ring
  · refine ⟨(2,2),by decide,?_⟩
    apply Prod.ext <;> norm_num [clockwise,pick,prod,diff,embed_pair] <;> ring
  · refine ⟨(1,1),by decide,?_⟩
    apply Prod.ext <;> norm_num [rotationCenter,pick,prod,diff,embed_pair] <;> ring
  · refine ⟨(1,-1),by decide,?_⟩
    apply Prod.ext <;> norm_num [rotationCenter,pick,prod,diff,embed_pair] <;> ring

theorem similar (a m n : Point) (ne : m ≠ n) :
    ∃ f : SimMap, ∀ z, f.emb z = act a (diff n m) z := by
  let k := squaredDist n m
  have pos : 0 < k := by
    unfold k squaredDist
    by_contra! nonpos
    have hx : (n.1 - m.1)^2 = 0 := by linarith [sq_nonneg (n.1-m.1),sq_nonneg (n.2-m.2)]
    have hy : (n.2 - m.2)^2 = 0 := by linarith [sq_nonneg (n.1-m.1),sq_nonneg (n.2-m.2)]
    exact ne (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp hy))).symm
  let g := act a (diff n m)
  have d (x y : Point) : squaredDist (g x) (g y) = k * squaredDist x y := by
    simp only [squaredDist,k,g,act,prod,diff]
    ring
  have inj : Function.Injective g := by
    intro x y eq
    have h : k * squaredDist x y = 0 := by rw [← d,eq]; simp [squaredDist]
    have hs := (mul_eq_zero.mp h).resolve_left pos.ne'
    unfold squaredDist at hs
    have hx : (x.1 - y.1)^2 = 0 := by linarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
    have hy : (x.2 - y.2)^2 = 0 := by linarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
    exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx)) (sub_eq_zero.mp (sq_eq_zero_iff.mp hy))
  exact ⟨⟨⟨g,inj⟩,k,pos,d⟩,fun _ => rfl⟩

private theorem place {L : List ZPoint} {a b m n : ZPoint} {u v : Point}
    (ne : m ≠ n) (ha : embed a = pick u v (embed m)) (hb : embed b = pick u v (embed n)) :
    ∃ f : SimMap, (insert u (insert v (plane L))).map f.emb = plane (join L a b m n) := by
  obtain ⟨f,hf⟩ := similar (embed a) (embed m) (embed n) (embed.injective.ne ne)
  have hu : f.emb u = embed (mul (sub (0,0) m) (sub b a)) := by
    rw [hf,embed_mul,embed_sub,embed_sub,ha,hb]
    apply Prod.ext <;> norm_num [act,pick,prod,diff,embed_pair] <;> ring
  have hv : f.emb v = embed (mul (sub (2,0) m) (sub b a)) := by
    rw [hf,embed_mul,embed_sub,embed_sub,ha,hb]
    apply Prod.ext <;> norm_num [act,pick,prod,diff,embed_pair] <;> ring
  let transform (z : ZPoint) := mul (sub z a) (sub n m)
  have hz (z : ZPoint) : f.emb (embed z) = embed (transform z) := by
    unfold transform
    rw [hf,embed_mul,embed_sub,embed_sub]
    rfl
  have shift : (plane L).map f.emb = plane (L.map transform) := by
    induction L with
    | nil => simp [plane]
    | cons z L ih =>
      simp only [plane,List.toFinset_cons,map_insert,List.map_cons,hz] at ih ⊢
      rw [ih]
  refine ⟨f,?_⟩
  rw [map_insert,map_insert,hu,hv,shift]
  simp only [plane,join,List.toFinset_cons,map_insert,transform]

theorem order {L : List ZPoint} {x y : ZPoint} (hx : x ∈ L) (hy : y ∈ L)
    (ne : x ≠ y) : (x,y) ∈ pairs L ∨ (y,x) ∈ pairs L := by
  induction L with
  | nil => simp at hx
  | cons z L ih =>
    rw [pairs]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr
        ⟨y,(List.mem_cons.mp hy).resolve_left ne.symm,rfl⟩)))
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x,hx',rfl⟩)))
    exact (ih hx' hy').imp (fun h => List.mem_append.mpr (Or.inr h))
      (fun h => List.mem_append.mpr (Or.inr h))

/-- 若两个不同补点已在整数核内，核与外点对同时落在有限的整数表中。 -/
theorem reflect_pair {L : List ZPoint} {u v : Point}
    {a b : Point} (ha : a ∈ plane L) (hb : b ∈ plane L) (ab : a ≠ b)
    (ca : a ∈ sixThirds u v) (cb : b ∈ sixThirds u v) :
    ∃ Q ∈ frames L, ∃ f : SimMap,
      (insert u (insert v (plane L))).map f.emb = plane Q := by
  obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
  obtain ⟨m,hm,am⟩ := coeff ca
  obtain ⟨n,hn,bn⟩ := coeff cb
  have mn : m ≠ n := fun e => ab (by rw [am,bn,e])
  have xy : x ≠ y := fun e => ab (by rw [e])
  have belongs {i j r s : ZPoint} (hi : i ∈ L) (hj : j ∈ L) (ij : i ≠ j)
      (hrs : (r,s) ∈ pairs coeffs) : join L i j r s ∈ frames L := by
    refine List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,?_⟩⟩
    simp only [beq_iff_eq,ij,↓reduceIte]
    exact List.mem_map.mpr ⟨(r,s),hrs,rfl⟩
  have mx := List.mem_toFinset.mp hx
  have my := List.mem_toFinset.mp hy
  rcases order hm hn mn with good | good
  · exact ⟨_,belongs mx my xy good,place mn am bn⟩
  · exact ⟨_,belongs my mx xy.symm good,place mn.symm bn am⟩

theorem frames_length {L Q : List ZPoint} (mem : Q ∈ frames L) : Q.length = L.length + 2 := by
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
  split at h
  · simp at h
  · obtain ⟨⟨m,n⟩,_,rfl⟩ := List.mem_map.mp h
    simp [join]

/-- 两个不同外点加入后仍保留原始核坐标的相似像。 -/
theorem frame_cover {P B : Finset Point} {L : List ZPoint} (h : DoubleAnchor P B)
    {e : SimMap} (eq : B.map e.emb = plane L) :
    ∃ S ⊆ P, S.card = B.card + 2 ∧ ∃ Q ∈ frames L, ∃ f : SimMap, S.map f.emb = plane Q := by
  obtain ⟨sub,_,_,_,u,hu,v,hv,ne,a,ha,b,hb,ab,ca,cb⟩ := h
  have x : e.emb a ∈ plane L := by rw [← eq]; exact mem_map_of_mem _ ha
  have y : e.emb b ∈ plane L := by rw [← eq]; exact mem_map_of_mem _ hb
  obtain ⟨Q,hQ,f,hf⟩ := reflect_pair x y (e.emb.injective.ne ab)
    (e.complete_pair ne ca) (e.complete_pair ne cb)
  obtain ⟨up,ub⟩ := mem_sdiff.mp hu
  obtain ⟨vp,vb⟩ := mem_sdiff.mp hv
  refine ⟨insert u (insert v B),insert_subset up (insert_subset vp sub),?_,Q,hQ,e.thenMap f,?_⟩
  · rw [card_insert_of_notMem (by simp [ne,ub]),card_insert_of_notMem vb]
  · rw [← eq,← map_insert,← map_insert,map_map] at hf
    exact hf

end
end DoubleFrame

/-- 七点框架还需补回剩下的唯一外点。只保留互异点的框架。 -/
def doubleCandidates (L : List ZPoint) : List (List ZPoint) :=
  ((DoubleFrame.frames L).filter (fun Q => decide Q.Nodup)).flatMap fun Q =>
    if Q.length = 7 then
      ((places Q).filter fun z => !(Q.map twice).contains z).map fun z => z :: Q.map twice
    else [Q]

/-- 已知 S 少一个点，且已经整数化。由于 P 约化，剩余点的像在补点列表内。 -/
theorem complete_one {P S : Finset Point} {Q : List ZPoint} {f : SimMap}
    (red : Reduced P (triangles P)) (sub : S ⊆ P) (size : S.card + 1 = P.card)
    (rep : S.map f.emb = plane Q) :
    ∃ z ∈ places Q, z ∉ Q.map twice ∧ ∃ h : SimMap, P.map h.emb = plane (z :: Q.map twice) := by
  have one : (P \ S).card = 1 := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨v,hv⟩ := card_eq_one.mp one
  obtain ⟨vp,vs⟩ := mem_sdiff.mp (show v ∈ P \ S by rw [hv]; simp)
  have full : insert v S = P := by
    have eq := union_sdiff_of_subset sub
    rw [hv,union_comm,singleton_union] at eq
    exact eq
  let h := f.thenMap scale2
  have old : S.map h.emb = plane (Q.map twice) := by
    rw [← plane_twice,← rep,map_map]
    rfl
  have total : insert (h.emb v) (plane (Q.map twice)) = P.map h.emb := by
    rw [← old,← map_insert,full]
  have fresh : h.emb v ∉ plane (Q.map twice) := by rw [← old]; simp [vs]
  have pos : 0 < degree (triangles (insert (h.emb v) (plane (Q.map twice)))) (h.emb v) := by
    obtain ⟨T,hT⟩ := card_pos.mp (red v vp)
    obtain ⟨ht,vT⟩ := mem_filter.mp hT
    obtain ⟨s,t⟩ := (mem_triangles P T).mp ht
    rw [total]
    exact card_pos.mpr ⟨T.map h.emb,mem_filter.mpr
      ⟨(mem_triangles _ _).mpr ⟨map_subset_map.mpr s,(h.triangle T).mpr t⟩,mem_map_of_mem _ vT⟩⟩
  obtain ⟨z,hz,he,_⟩ := increment fresh pos
  refine ⟨z,hz,?_,h,?_⟩
  · intro hz'
    exact fresh (he ▸ (show embed z ∈ plane (Q.map twice) from
      mem_map_of_mem _ (List.mem_toFinset.mpr hz')))
  · rw [← total,← he]
    simp [plane]

private theorem no_repeat {Q : List ZPoint} (h : Q.toFinset.card = Q.length) : Q.Nodup := by
  induction Q with
  | nil => simp
  | cons a Q ih =>
    rw [List.toFinset_cons,List.length_cons] at h
    have fresh : a ∉ Q.toFinset := by
      intro bad
      rw [insert_eq_of_mem bad] at h
      have := List.toFinset_card_le Q
      omega
    rw [card_insert_of_notMem fresh] at h
    exact List.nodup_cons.mpr ⟨by simpa using fresh, ih (by omega)⟩

/-- 在双锚分支，只需给出核的整数代表，就可以通过有限运算得到整个八点集的代表。 -/
theorem double_cover {P B : Finset Point} {L : List ZPoint} (size : P.card = 8)
    (red : Reduced P (triangles P)) (h : DoubleAnchor P B) (nodup : L.Nodup)
    {e : SimMap} (eq : B.map e.emb = plane L) :
    ∃ Q ∈ doubleCandidates L, ∃ f : SimMap, P.map f.emb = plane Q := by
  obtain ⟨S,sub,n,Q,hQ,f,hf⟩ := DoubleFrame.frame_cover h eq
  have b := congrArg Finset.card eq
  rw [card_map,plane,card_map,List.toFinset_card_of_nodup nodup] at b
  have len := DoubleFrame.frames_length hQ
  have q := congrArg Finset.card hf
  rw [card_map,plane,card_map] at q
  have no : Q.Nodup := no_repeat (by omega)
  have mem : Q ∈ (DoubleFrame.frames L).filter (fun R => decide R.Nodup) :=
    List.mem_filter.mpr ⟨hQ, by simp [no]⟩
  rcases h.2.2.2.1 with ⟨five,_⟩ | ⟨six,_⟩
  · obtain ⟨z,hz,fresh,g,hg⟩ := complete_one red sub (by omega) hf
    refine ⟨_,List.mem_flatMap.mpr ⟨Q,mem,?_⟩,g,hg⟩
    rw [if_pos (show Q.length = 7 by omega)]
    exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp [fresh]⟩,rfl⟩
  · rw [eq_of_subset_of_card_le sub (by omega)] at hf
    refine ⟨Q,List.mem_flatMap.mpr ⟨Q,mem,?_⟩,f,hf⟩
    rw [if_neg (show Q.length ≠ 7 by omega)]
    simp

#print axioms DoubleFrame.frame_cover
#print axioms double_cover

end Triangles16.Cert
