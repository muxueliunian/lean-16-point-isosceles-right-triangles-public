import Hand16.Grid

/-! The centre displacement after undoing a quarter-turn. -/
namespace Triangles16.Hand
open Finset
noncomputable section

def step (a b : Point) : Point :=
  ((a.1-b.1)+(a.2-b.2),(a.2-b.2)-(a.1-b.1))

theorem step_ne_zero {a b : Point} (h : a ≠ b) : step a b ≠ 0 := by
  intro e
  have x : (a.1-b.1)+(a.2-b.2) = 0 := congrArg Prod.fst e
  have y : (a.2-b.2)-(a.1-b.1) = 0 := congrArg Prod.snd e
  exact h (Prod.ext (by linarith) (by linarith))

theorem step_reverse (a b : Point) : step b a = -step a b := by
  ext <;> simp [step] <;> ring

theorem step_chain (a b c : Point) : step a b + step b c = step a c := by
  ext <;> simp [step] <;> ring

theorem deficit_neg (E : Finset Point) (w : Point) : deficit E (-w) = deficit E w := by
  have count (v : Point) :
      (E.filter fun x => x+v ∈ E).card + deficit E v = E.card :=
    card_filter_add_card_filter_not (s := E) (fun x => x+v ∈ E)
  have eq : (E.filter fun x => x+w ∈ E).card = (E.filter fun x => x+ -w ∈ E).card := by
    refine card_bij (fun x _ => x+w) ?_ ?_ ?_
    · intro x hx
      obtain ⟨m,p⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨p,by simpa using m⟩
    · exact fun _ _ _ _ h => add_right_cancel h
    · intro x hx
      obtain ⟨m,p⟩ := mem_filter.mp hx
      exact ⟨x+ -w,mem_filter.mpr ⟨p,by simpa using m⟩,by simp⟩
  have := count w
  have := count (-w)
  omega

theorem D_neg (E : Finset Point) (w : Point) : D E (-w) = D E w := by
  have t : Grid.turn (-w) = -Grid.turn w := by ext <;> simp [Grid.turn]
  change deficit E (-w) + deficit E (Grid.turn (-w)) = _
  rw [t,deficit_neg,deficit_neg]
  rfl

theorem D_turn (E : Finset Point) (w : Point) : D E (Grid.turn w) = D E w := by
  change deficit E (Grid.turn w) + deficit E (Grid.turn (Grid.turn w)) = _
  rw [Grid.turn_twice,deficit_neg,Nat.add_comm]
  rfl

#print axioms step_ne_zero
#print axioms deficit_neg
end
end Triangles16.Hand
