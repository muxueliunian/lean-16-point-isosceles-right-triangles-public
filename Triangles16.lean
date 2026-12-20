import Triangles16.TwoMore
import Triangles16.Obstruction
import Triangles16.FourMore
import Triangles16.Wide
import Triangles16.Trail7Extra
import Triangles16.Inverse
import Triangles16.TrailNormal
import Triangles16.DoubleProof

/-! 任意十六个互异实平面点的极值及全部等号情形。 -/
namespace Triangles16

/-- 普通路径从一个三角形开始。双锚路径分别从五点核与六点核开始。 -/
theorem maximum_sixteen_unique : Conjecture ∧ ExtremalUnique :=
  Cert.Trail.both_of_dense ⟨Cert.Trail.normal, Cert.Trail.five, Cert.Trail.sixFrames⟩

theorem maximum_sixteen : IsGreatest attainableCounts 97 :=
  maximum_sixteen_unique.1

theorem upper_sixteen (P : Finset Point) (size : P.card = 16) :
    (triangles P).card ≤ 97 :=
  maximum_sixteen.2 (show (triangles P).card ∈ attainableCounts from
    ⟨P, triangles P, size, mem_triangles P, rfl⟩)

/-- 恰好达到最大值的所有点集，都与给出的十六点样本相似，反之亦然。 -/
theorem classify_sixteen (P : Finset Point) (size : P.card = 16) :
    (triangles P).card = 97 ↔ ∃ e : SimMap, P.map e.emb = Witness.sample.map Witness.embed := by
  refine ⟨maximum_sixteen_unique.2 P _ size (mem_triangles P), ?_⟩
  rintro ⟨e, he⟩
  obtain ⟨Q, F, hq, hf, score⟩ := attainable_97
  obtain ⟨f, eq⟩ := maximum_sixteen_unique.2 Q F hq hf score
  rw [Cert.family_eq hf] at score
  rw [← e.score, he, ← eq, f.score, score]

/-- 任意两个极值构型之间都存在全平面相似变换，允许镜像。 -/
theorem similar_extremizers {P Q : Finset Point} (hp : P.card = 16) (hq : Q.card = 16)
    (sp : (triangles P).card = 97) (sq : (triangles Q).card = 97) :
    ∃ e : SimMap, P.map e.emb = Q := by
  obtain ⟨e, he⟩ := (classify_sixteen P hp).mp sp
  obtain ⟨f, hf⟩ := (classify_sixteen Q hq).mp sq
  exact SimMap.of_common_image e f (he.trans hf.symm)

end Triangles16
