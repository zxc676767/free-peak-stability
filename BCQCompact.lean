import BCTResult
import BCMBase
import BCSResult
noncomputable section
open Set Filter
open scoped Topology Pointwise Classical
namespace Planar.BCQ
open Dimension NP BCL BCS BCT BCM YH
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β B : ℝ}
    {l : ι → Dual (n+1)} {h g m k y : ι → ℝ} {x : Space (n+1)}


def feasible (l : ι → Dual (n+1)) (h g m : ι → ℝ) :=
  {y | m*g-y ∈ LinearMap.range (weighted l h m)}

omit [Fintype ι] in
theorem feasible_iff : y ∈ feasible l h g m ↔ ∃ b x, m*(g-shift l h b x)=y := by
  constructor
  · rintro ⟨⟨b,x⟩,he⟩
    change m*shift l h b x=m*g-y at he
    exact ⟨b,x,by rw [mul_sub,he,sub_sub_cancel]⟩
  rintro ⟨b,x,rfl⟩
  refine ⟨(b,x),?_⟩
  rw [mul_sub,sub_sub_cancel]
  rfl

theorem compact (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) :
    IsCompact (BCM.low (feasible l h g m) (game n s k 1) B c) := by
  let P := price (n+1) s (-c)
  let N := fun i => negPrice (n+1) s c (k i)
  have hp : 0<P := price_pos (by omega) hs (YJ.flip hc)
  have hn' : ∀ i, 0<N i := by
    intro i
    unfold N negPrice
    split
    · exact (price_pos (by omega) hs hc).trans (IDE.premium hn hs hc)
    exact price_pos (by omega) hs hc
  have hh : IsClosed (feasible l h g m) :=
    (LinearMap.range (weighted l h m)).closed_of_finiteDimensional.preimage
      (continuous_const.sub continuous_id)
  exact (box_compact P N B).of_isClosed_subset
    (hh.inter (isClosed_le (cost_continuous P N 1) continuous_const))
    (fun _ hy => bounded hp hn' hy.2)

theorem convex_low (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) :
    Convex ℝ (BCM.low (feasible l h g m) (game n s k 1) B c) := by
  intro v hv w hw a b ha hb hab
  constructor
  · have he : m*g-(a • v+b • w) = a • (m*g-v)+b • (m*g-w) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,hab,one_smul]
    change m*g-_ ∈ LinearMap.range _
    rw [he]
    exact (LinearMap.range (weighted l h m)).convex hv.1 hw.1 ha hb hab
  have hh := (BCT.convex hn hs k (m:=(1:ι→ℝ)) (fun _ => zero_le_one) hc).2
    (mem_univ v) (mem_univ w) ha hb hab
  rw [smul_eq_mul,smul_eq_mul] at hh
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hv.2 ha)
    (mul_le_mul_of_nonneg_left hw.2 hb)).trans_eq (by rw [←add_mul,hab,one_mul]))

end Planar.BCQ
