import Hand16.HitsPlane

/-! Two segments give at least five possible positions. -/
namespace Triangles16.Hand
open Finset Grid HitPlane
noncomputable section
namespace Segments
variable {a b c d p q w : Point}

private def triple (p w : Point) : Cloud := {p,p+w,p-w}

private theorem three (p : Point) (hw : w ≠ 0) : (triple p w).card = 3 := by
  have h := grow hw p
  have h' := grow hw (p-w)
  rw [sub_add_cancel] at h'
  rw [triple,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  · simp only [mem_singleton]
    exact fun e => (h'.trans h).ne' (congrArg (proj w) e)
  · simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun e => h.ne (congrArg (proj w) e),fun e => h'.ne' (congrArg (proj w) e)⟩

private theorem level {x : Point} (m : x ∈ triple p w) :
    proj (turn w) x = proj (turn w) p := by
  simp only [triple,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · rfl
  · exact horiz _ _
  · simpa using (horiz w (p-w)).symm

private theorem perp (hw : w ≠ 0) (p q : Point) :
    5 ≤ (triple p w ∪ triple q (turn w)).card := by
  have cap : (triple p w ∩ triple q (turn w)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    refine separate (turn_ne hw) ?_ ?_
    · exact (level (mem_inter.mp hx).1).trans (level (mem_inter.mp hy).1).symm
    · exact (level (mem_inter.mp hx).2).trans (level (mem_inter.mp hy).2).symm
  have t := card_union_add_card_inter (triple p w) (triple q (turn w))
  rw [three p hw,three q (turn_ne hw)] at t
  omega

private def box (a b c d : Point) : Cloud :=
  {a+turn c,a+turn d,b+turn c,b+turn d}

private theorem swap_last (a b c d : Point) : box a b c d = box a b d c := by
  ext x
  simp only [box,mem_insert,mem_singleton]
  tauto

private theorem degenerate (e : a + turn c = b + turn d) :
    box a b c d = triple (a+turn c) (a-b) := by
  have one : a+turn d = a+turn c+(a-b) := by rw [e]; abel
  have two : b+turn c = a+turn c-(a-b) := by abel
  ext x
  simp only [box,triple,mem_insert,mem_singleton,← e,one,two]
  tauto

private theorem rotate_eq (e : a + turn c = b + turn d) :
    c + turn b = d + turn a := by
  have x := congrArg Prod.fst e
  have y := congrArg Prod.snd e
  simp only [turn,Prod.fst_add,Prod.snd_add] at x y
  apply Prod.ext <;> simp only [turn,Prod.fst_add,Prod.snd_add] <;> linarith only [x,y]

private theorem on_lines (ab : a ≠ b) (e : a + turn c = b + turn d) :
    5 ≤ (box a b c d ∪ box c d a b).card := by
  have rot := rotate_eq e
  have h : c-d = turn (a-b) := by
    rw [turn_minus,sub_eq_sub_iff_add_eq_add,add_comm (turn a)]
    exact rot
  rw [degenerate e,swap_last c d a b,degenerate rot,h]
  exact perp (sub_ne_zero.mpr ab) _ _

private theorem four (ab : a ≠ b) (cd : c ≠ d)
    (e : a+turn c ≠ b+turn d) (e' : a+turn d ≠ b+turn c) :
    (box a b c d).card = 4 := by
  have ne := turn_inj.ne cd
  rw [box,card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  all_goals simp [e,e',ab,ne]

private theorem mirror (a b c d : Point) (x : Point) (m : x ∈ box a b c d) :
    a+b+turn (c+d)-x ∈ box a b c d := by
  simp only [box,mem_insert,mem_singleton,turn_plus] at m ⊢
  rcases m with rfl|rfl|rfl|rfl
  · right; right; right; abel
  · right; right; left; abel
  · right; left; abel
  · left; abel

private theorem separate_boxes (ab : a ≠ b) (cd : c ≠ d) (ac : a ≠ c) (ad : a ≠ d) :
    5 ≤ (box a b c d ∪ box c d a b).card := by
  by_cases e : a + turn c = b + turn d
  · exact on_lines ab e
  by_cases e' : a + turn d = b + turn c
  · have r := on_lines ab e'
    rwa [swap_last a b d c,show box d c a b = box c d a b by
      ext x; simp only [box,mem_insert,mem_singleton]; tauto] at r
  have f := four ab cd e e'
  have g := four cd ab (fun h => e' (rotate_eq h)) (fun h => e (by
    have hh := rotate_eq h
    exact hh.symm))
  by_contra! small
  have first := eq_of_subset_of_card_le
    (subset_union_left (s₁ := box a b c d) (s₂ := box c d a b)) (by omega)
  have second := eq_of_subset_of_card_le
    (subset_union_right (s₁ := box a b c d) (s₂ := box c d a b)) (by omega)
  have eq := first.trans second.symm
  have ne : (box a b c d).Nonempty := card_pos.mp (by omega)
  have mid := unique_midpoint ne (mirror a b c d) (q := c+d+turn (a+b)) (by
    rw [eq]; exact mirror c d a b)
  have mem : a + turn c ∈ box c d a b := by rw [← eq]; simp [box]
  simp only [box,mem_insert,mem_singleton] at mem
  have m := congrArg Prod.fst mid
  have n := congrArg Prod.snd mid
  simp only [Prod.fst_add,Prod.snd_add,turn] at m n
  rcases mem with h|h|h|h
  · apply ac
    have x := congrArg Prod.fst h
    have y := congrArg Prod.snd h
    simp only [turn,Prod.fst_add,Prod.snd_add] at x y
    apply Prod.ext <;> linarith
  · apply e
    have x := congrArg Prod.fst h
    have y := congrArg Prod.snd h
    simp only [turn,Prod.fst_add,Prod.snd_add] at x y
    apply Prod.ext <;> simp only [turn,Prod.fst_add,Prod.snd_add] <;> linarith
  · apply e
    have x := congrArg Prod.fst h
    have y := congrArg Prod.snd h
    simp only [turn,Prod.fst_add,Prod.snd_add] at x y
    apply Prod.ext <;> simp only [turn,Prod.fst_add,Prod.snd_add] <;> linarith
  · apply ad
    have x := congrArg Prod.fst h
    have y := congrArg Prod.snd h
    simp only [turn,Prod.fst_add,Prod.snd_add] at x y
    apply Prod.ext <;> linarith

end Segments
open Segments

theorem support22 {U V : Cloud} (hd : Disjoint U V)
    (u : U.card = 2) (v : V.card = 2) : 5 ≤ (candidates U V).card := by
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp u
  obtain ⟨c,d,cd,rfl⟩ := card_eq_two.mp v
  have ha : a ∈ ({a,b} : Cloud) := by simp
  have hb : b ∈ ({a,b} : Cloud) := by simp
  have hc : c ∈ ({c,d} : Cloud) := by simp
  have hd' : d ∈ ({c,d} : Cloud) := by simp
  refine (separate_boxes ab cd (disjoint_iff_ne.mp hd _ ha _ hc)
    (disjoint_iff_ne.mp hd _ ha _ hd')).trans ((card_le_card ?_).trans (numerator_le _ _))
  intro x m
  simp only [box,mem_union,mem_insert,mem_singleton] at m
  rcases m with (rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)
  · exact HitPlane.left ha hc
  · exact HitPlane.left ha hd'
  · exact HitPlane.left hb hc
  · exact HitPlane.left hb hd'
  · exact HitPlane.right ha hc
  · exact HitPlane.right hb hc
  · exact HitPlane.right ha hd'
  · exact HitPlane.right hb hd'

#print axioms support22
end
end Triangles16.Hand
