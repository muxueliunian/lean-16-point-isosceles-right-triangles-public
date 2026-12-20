import Triangles16.GridStep

/-!
坐标超出快速网格时，允许回退到按完整坐标建树的验算。
此处只接受没有达标补点的八点构型。任何漏掉的达标位置都会使检查失败。
-/
namespace Triangles16.Cert.Grid
open Witness

def dead (L : List ZPoint) : Bool :=
  decide (L.length = 8 ∧ (L.map twice).Nodup ∧ cap L (Bag.build (places L)) ≤ 20) &&
    (rise 17 L).isEmpty

theorem dead_safe {L : List ZPoint} (ok : dead L = true) : Safe 7 L := by
  obtain ⟨guard,empty⟩ := Bool.and_eq_true_iff.mp ok
  have limit := (of_decide_eq_true guard).2.2
  apply safe_step (k := 6) (cap_upper L) limit
  intro z m free high
  let t := Bag.build (places L)
  have live : 0 < t.get z := by
    unfold t
    rw [Bag.get_build]
    exact List.count_pos_iff.mpr m
  have gate : 17 ≤ cap L t + t.get z := by
    unfold t
    rw [Bag.get_build]
    exact high
  have found : z :: L.map twice ∈ rise 17 L :=
    List.mem_map.mpr ⟨z,Bag.selected live (Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true gate,by simp [free]⟩),rfl⟩
  have eq : rise 17 L = [] := by simpa using empty
  simp [eq] at found

def stopped (P : List ZPoint) (ok : dead P = true) : Checked 7 :=
  ⟨P,dead_safe ok⟩

#print axioms dead_safe
end Triangles16.Cert.Grid
