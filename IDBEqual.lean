import IDBBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDB
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e : ℝ}

theorem linear_rigid (hn : 1<n) (he : ∀ᵐ ξ ∂volume.restrict (Ioc (0:ℝ) 1), b+slope n ξ*v=t) :
    b=t ∧ v=0 := by
  have hf : (fun ξ => b+slope n ξ*v) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] (fun _ => t) :=
    ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) he
  have hg := Measure.eqOn_open_of_ae_eq hf isOpen_Ioo
    (by unfold slope;fun_prop) continuousOn_const
  have h₁ : b+slope n (1/4)*v=t := hg (by constructor <;> norm_num : (1:ℝ)/4∈Ioo 0 1)
  have h₂ : b+slope n (1/2)*v=t := hg (by constructor <;> norm_num : (1:ℝ)/2∈Ioo 0 1)
  have hz : v=0 := (mul_eq_zero.mp (show (slope n (1/4)-slope n (1/2))*v=0 by
    linarith only [h₁,h₂])).resolve_left (sub_ne_zero.mpr
      (slope_strict hn (by norm_num : (1:ℝ)/4<1/2)).ne)
  exact ⟨by simpa [hz] using h₁,hz⟩

theorem charge (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hr : 0≤r) (u : ℝ) :
    r * price n s c ≤ cutCost n s c r u ∧
      (cutCost n s c r u = r * price n s c ↔ u=r*a n s c) := by
  unfold cutCost
  rw [←eq_sub_iff_add_eq]
  constructor
  · linarith only [fee_le (by omega) hs hc hr (u-q n s*r)]
  · rw [fee_eq (by omega) hs hc hr]
    constructor <;> intro he <;> linarith only [he]

theorem positive (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hr : 0≤r) (b v : ℝ) :
    r * price n s c ≤ cost n s c r b v ∧
      (cost n s c r b v = r * price n s c ↔ b=r*a n s c ∧ v=0) := by
  let g := fun ξ => den n ξ * cutCost n s c r (b+slope n ξ*v)-den n ξ*(r*price n s c)
  have hi : IntegrableOn g (Ioc 0 1) :=
    (int_cost hn hs c r b v).sub ((den_int n).mul_const _)
  have h₀ : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (charge hn hs hc hr _).1
      (strict_den hn hξ.1).le)
  have he : (∫ ξ in Ioc 0 1, g ξ) = cost n s c r b v-r*price n s c := by
    unfold g cost
    rw [integral_sub (int_cost hn hs c r b v) ((den_int n).mul_const _),
      integral_mul_const,mass hn,one_mul]
  refine ⟨sub_nonneg.mp ((integral_nonneg_of_ae h₀).trans_eq he),?_,?_⟩
  · intro h
    have ha := (integral_eq_zero_iff_of_nonneg_ae h₀ hi).mp (he.trans (sub_eq_zero.mpr h))
    apply linear_rigid hn
    filter_upwards [ha,ae_restrict_mem measurableSet_Ioc] with ξ hξ hx
    exact (charge hn hs hc hr _).2.mp (mul_left_cancel₀ (strict_den hn hx.1).ne'
      (sub_eq_zero.mp hξ))
  · rintro ⟨rfl,rfl⟩
    rw [const_cost hn]
    exact (charge hn hs hc hr _).2.mpr rfl
end Planar.IDB
