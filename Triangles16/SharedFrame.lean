import Triangles16.IntegerPin
import Triangles16.Viable

/-! 共同锚点分支。把锚点平移到原点后直接乘上相对位置的八倍，消除分母。 -/
namespace Triangles16.Cert
open Finset Witness Frame

namespace SharedFrame
open DoubleFrame

def shift (L : List ZPoint) (a m : ZPoint) : List ZPoint :=
  L.map (fun p => mul (sub p a) m)

def outer (a b : ZPoint) := mul (8,0) (sub b a)

def squarePairs (u : ZPoint) : List (ZPoint × ZPoint) :=
  (pairs (six (0,0) u)).filter fun vw =>
    decide ((faces [vw.1,vw.2,twice u,(0,0)]).card = 4)

def complete (L : List ZPoint) (u : ZPoint) (options : List (ZPoint × ZPoint)) :
    List (List ZPoint) :=
  options.map fun vw => vw.1 :: vw.2 :: twice u :: L.map twice

def codes (L : List ZPoint) (b : ZPoint) : List ZPoint :=
  if b ∈ L.map twice then pinCodes 3 else (pinCodes 2).map twice

def candidates (L : List ZPoint) : List (List ZPoint) :=
  (L.map twice).flatMap fun a => (pool L).flatMap fun b =>
    if a == b then [] else
      let x := outer a b
      let options := squarePairs x
      (codes L b).flatMap fun m =>
        if m == (0,0) then [] else complete (shift (L.map twice) a m) x options

noncomputable section

private theorem frame {a b : ZPoint} {u : Point} {L : List ZPoint} (ne : embed a ≠ embed b)
    (h : embed b ∈ reach {embed a,u} 3)
    (alt : b ∈ L.map twice ∨ embed b ∈ reach {embed a,u} 2) :
    ∃ m ∈ codes L b, m ≠ (0,0) ∧ ∃ f : SimMap,
      (∀ z : ZPoint, f.emb (embed z) = embed (mul (sub z a) m)) ∧
      f.emb (embed a) = embed (0,0) ∧ f.emb u = embed (outer a b) := by
  have picked : ∃ m ∈ codes L b, prod (diff u (embed a)) (embed m) =
      (8*((embed b).1-(embed a).1),8*((embed b).2-(embed a).2)) := by
    unfold codes
    split
    · exact get_code h
    next out => exact get_code_two (alt.resolve_left out)
  obtain ⟨m,hm,eq⟩ := picked
  have nz : m ≠ (0,0) := by
    intro he
    subst m
    have e1 := congrArg Prod.fst eq
    have e2 := congrArg Prod.snd eq
    simp only [prod,embed_pair,Int.cast_zero,mul_zero,zero_sub,add_zero] at e1 e2
    apply ne
    apply Prod.ext <;> simp only [embed_pair] <;> linarith
  obtain ⟨f,hf⟩ := similar (embed a) (embed (0,0)) (embed m) (embed.injective.ne nz.symm)
  have dm : diff (embed m) (embed (0,0)) = embed m := by simp [diff,embed_pair]
  refine ⟨m,hm,nz,f,?_,?_,?_⟩
  · intro z
    rw [hf,dm,embed_mul,embed_sub]
    rfl
  · rw [hf,dm]
    simp [act,prod,diff,embed_pair]
  · rw [hf,dm]
    unfold act outer
    rw [eq,embed_mul,embed_sub]
    apply Prod.ext <;> norm_num [prod,diff,embed_pair]

private theorem move {L : List ZPoint} {a m : ZPoint} {f : SimMap}
    (hf : ∀ z : ZPoint, f.emb (embed z) = embed (mul (sub z a) m)) :
    (plane L).map f.emb = plane (shift L a m) := by
  induction L with
  | nil => simp [plane,shift]
  | cons z L ih =>
    simp only [plane,shift,List.map_cons,List.toFinset_cons,map_insert,hf] at ih ⊢
    rw [ih]

private theorem finish {S : Finset Point} {L : List ZPoint} {a u v w : Point}
    {x : ZPoint} (e : SimMap) (base : S.map e.emb = plane L)
    (ha : e.emb a = embed (0,0)) (hu : e.emb u = embed x)
    (ne : a ≠ u) (vw : v ≠ w)
    (hv : v ∈ sixThirds a u) (hw : w ∈ sixThirds a u)
    (block : (triangles {v,w,u,a}).card = 4) :
    ∃ Q ∈ complete L x (squarePairs x), ∃ f : SimMap,
      (insert v (insert w (insert u S))).map f.emb = plane Q := by
  obtain ⟨i,hi,ei⟩ := cover_six (0,0) x (scale2.emb (e.emb v)) (by
    have h := scale2.complete_pair (e.emb.injective.ne ne) (e.complete_pair ne hv)
    rw [ha,hu,scale2_embed,scale2_embed] at h
    exact h)
  obtain ⟨j,hj,ej⟩ := cover_six (0,0) x (scale2.emb (e.emb w)) (by
    have h := scale2.complete_pair (e.emb.injective.ne ne) (e.complete_pair ne hw)
    rw [ha,hu,scale2_embed,scale2_embed] at h
    exact h)
  have ij : i ≠ j := by
    intro eq
    exact vw (e.emb.injective (scale2.emb.injective (ei.symm.trans (eq ▸ ej))))
  have rep : (insert v (insert w (insert u S))).map (e.thenMap scale2).emb =
      plane (i :: j :: twice x :: L.map twice) := by
    change (insert v (insert w (insert u S))).map (e.emb.trans scale2.emb) = _
    rw [← map_map]
    simp only [map_insert,base,hu,← ei,← ej,scale2_embed,plane_twice]
    simp [plane]
  have small : ({v,w,u,a} : Finset Point).map (e.thenMap scale2).emb =
      plane [i,j,twice x,(0,0)] := by
    change ({v,w,u,a} : Finset Point).map (e.emb.trans scale2.emb) = _
    rw [← map_map]
    have zero : twice (0,0) = (0,0) := by decide
    simp only [map_insert,map_singleton,ha,hu,← ei,← ej,scale2_embed,zero]
    simp [plane]
  have first : (faces [i,j,twice x,(0,0)]).card = 4 := by
    rw [← faces_score,← small,SimMap.score,block]
  have second : (faces [j,i,twice x,(0,0)]).card = 4 := by
    rw [← faces_score] at first ⊢
    simp only [plane,List.toFinset_cons] at first ⊢
    rwa [insert_comm j i]
  rcases order hi hj ij with h | h
  · exact ⟨_,List.mem_map.mpr ⟨(i,j),List.mem_filter.mpr ⟨h,decide_eq_true first⟩,rfl⟩,_,rep⟩
  · refine ⟨_,List.mem_map.mpr ⟨(j,i),List.mem_filter.mpr ⟨h,decide_eq_true second⟩,rfl⟩,
      e.thenMap scale2,?_⟩
    rw [rep]
    simp only [plane,List.toFinset_cons]
    rw [insert_comm i j]

theorem cover {P B : Finset Point} {L : List ZPoint} {e : SimMap}
    (size : P.card = 8) (h : CommonAnchor P B) (ext : TwoSteps P)
    (rep : B.map e.emb = plane L) :
    ∃ Q ∈ candidates L, ∃ f : SimMap, P.map f.emb = plane Q := by
  obtain ⟨o,ho,block,k,hk,ok,u,hu,loc,alt⟩ := block_pin size h ext
  have count : (P \ B).card = 3 := by rw [card_sdiff_of_subset h.1,size,h.2.2.2.1]
  have no : o ∉ P \ B := fun hh => (mem_sdiff.mp hh).2 ho
  have two : ((P \ B).erase u).card = 2 := by rw [card_erase_of_mem hu,count]
  obtain ⟨v,hv,w,hw,vw⟩ := one_lt_card.mp (show 1 < ((P \ B).erase u).card by omega)
  have both : ((P \ B).erase u) = {v,w} :=
    (eq_of_subset_of_card_le (insert_subset hv (singleton_subset_iff.mpr hw))
      (by rw [two,card_pair vw])).symm
  have total : insert v (insert w (insert u B)) = P := by
    have r := insert_erase hu
    rw [both] at r
    have s := union_sdiff_of_subset h.1
    rw [← r,union_comm] at s
    rw [insert_union,insert_union,singleton_union] at s
    rw [insert_comm u v,insert_comm u w] at s
    exact s
  have uo : o ≠ u := fun eq => no (eq.symm ▸ hu)
  have vc := full_four count no block hu (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
  have wc := full_four count no block hu (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm
  let g := e.thenMap scale2
  have base : B.map g.emb = plane (L.map twice) := by
    rw [← plane_twice,← rep,map_map]
    rfl
  obtain ⟨a,ha,ao⟩ := mem_map.mp (show g.emb o ∈ plane (L.map twice) by
    rw [← base]; exact mem_map_of_mem _ ho)
  have old : e.emb k ∈ step (plane L) :=
    carry e (show B.map e.emb ⊆ plane L from rep.le) (mem_map_of_mem _ hk)
  obtain ⟨b,hb,bk⟩ := mem_map.mp (step_pool L (mem_map_of_mem _ old))
  change embed b = g.emb k at bk
  have ne : embed a ≠ embed b := by rw [ao,bk]; exact g.emb.injective.ne ok
  have moved := carry_reach g {o,u} 3 (mem_map_of_mem _ loc)
  rw [map_insert,map_singleton,← ao,← bk] at moved
  have options : b ∈ L.map twice ∨ embed b ∈ reach {embed a,g.emb u} 2 := by
    rcases alt with h | h
    · left
      have bk' : embed b ∈ plane (L.map twice) := by rw [bk,← base]; exact mem_map_of_mem _ h
      simpa [plane] using bk'
    · right
      have mem := carry_reach g {o,u} 2 (mem_map_of_mem _ h)
      rwa [map_insert,map_singleton,← ao,← bk] at mem
  obtain ⟨m,hm,nz,f,hf,fa,fu⟩ := frame ne moved options
  have next : B.map (g.thenMap f).emb = plane (shift (L.map twice) a m) := by
    rw [← move hf,← base,map_map]
    rfl
  have zero : (g.thenMap f).emb o = embed (0,0) := by
    change f.emb (g.emb o) = _
    rw [← ao,fa]
  have square : (triangles {v,w,u,o}).card = 4 := by
    have r := insert_erase hu
    rw [both] at r
    rw [← r] at block
    have eq : ({v,w,u,o} : Finset Point) = {o,u,v,w} := by
      ext p
      simp only [mem_insert,mem_singleton,or_left_comm,or_comm]
    rwa [eq]
  obtain ⟨Q,hQ,t,ht⟩ := finish (g.thenMap f) next zero fu uo vw vc wc square
  rw [total] at ht
  have ab : a ≠ b := fun eq => ne (by rw [eq])
  refine ⟨Q,List.mem_flatMap.mpr ⟨a,List.mem_toFinset.mp ha,List.mem_flatMap.mpr
    ⟨b,List.mem_toFinset.mp hb,?_⟩⟩,t,ht⟩
  simp only [beq_iff_eq,ab,↓reduceIte]
  exact List.mem_flatMap.mpr ⟨m,hm,by simpa only [beq_iff_eq,nz,↓reduceIte] using hQ⟩

#print axioms cover
end
end SharedFrame
end Triangles16.Cert
