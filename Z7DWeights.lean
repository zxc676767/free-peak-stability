import Z7DDefs

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7P
open QP
variable {m k i : ℕ} {c γ d a u v D : ℝ}


structure Good (c D : ℝ) : Prop where
  hc : c ∈ Ioo (0:ℝ) 1
  hD : 1 ≤ D
  hγ : 0 < gam c
  small : 6/D ≤ min (c^2/2) (gam c)
  curve : 1/D ≤ reserve c

theorem good_exists (hc : c ∈ Ioo (0:ℝ) 1) : ∃ D, Good c D := by
  have hp : 0 < gam c := by unfold gam;nlinarith [hc.1,hc.2]
  have hs : 0 < min (c^2/2) (gam c) := lt_min (half_pos (sq_pos_of_pos hc.1)) hp
  have hr : 0 < reserve c := div_pos hc.1 (sub_pos.mpr hc.2)
  have h₁ : Tendsto (fun D : ℝ => 6/D) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  have h₂ : Tendsto (fun D : ℝ => 1/D) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  obtain ⟨D,hD,hA,hB⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((h₁.eventually (gt_mem_nhds hs)).and (h₂.eventually (gt_mem_nhds hr)))).exists
  exact ⟨D,hc,hD,hp,hA.le,hB.le⟩

namespace Good

variable (h : Good c D)
include h

theorem D_pos : 0 < D := zero_lt_one.trans_le h.hD
theorem rad_pos (hm : 0 < m) : 0 < rad D m := by
  have := h.D_pos
  unfold rad; positivity

theorem rad_le (hm : 0 < m) : rad D m ≤ 1/D := by
  have hs : 1 ≤ Real.sqrt (m:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ m by exact_mod_cast hm)
  exact one_div_le_one_div_of_le h.D_pos (le_mul_of_one_le_right h.D_pos.le hs)

theorem rad_sq (hm : 0 < m) : (m:ℝ)*(rad D m)^2 ≤ 1/D := by
  have hp := h.D_pos
  rw [rad,div_pow,mul_pow,Real.sq_sqrt (by positivity),one_pow,← mul_div_assoc,
    mul_one,mul_comm (D^2)]
  have h₀ : (m:ℝ)/(m*D^2) = 1/D^2 := by field_simp
  rw [h₀]
  exact one_div_le_one_div_of_le hp (by nlinarith [h.hD])

omit h in
theorem gam_le (_h : Good c D) : gam c ≤ 1 := by unfold gam;nlinarith [sq_nonneg c]

theorem curvature (hm : 0 < m) (hk : k ≤ m) :
    (k:ℝ)*gam c*(rad D m)^2 ≤ reserve c := by
  refine le_trans ?_ ((h.rad_sq hm).trans h.curve)
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) h.gam_le).trans
    (by exact_mod_cast hk)) (sq_nonneg _)

theorem wt_bound (hm : 0 < m) (i : ℕ) :
    |wt c (gam c) (rad D m) m i - c^2| ≤ 6/D := by
  have hp := h.D_pos
  have hg := h.hγ
  have hr := h.rad_pos hm
  have hx := h.hc.1
  unfold wt
  split_ifs with hi
  · have h₁ : |2*c*gam c*covL c (rad D m)| ≤ 4/D := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*c*gam c)]
      have h₃ : 2*c*gam c ≤ 2 :=
        (mul_le_of_le_one_right (by positivity) h.gam_le).trans (by linarith [h.hc.2])
      have h₄ := (covL_bounds h.hc.2 hr.le).trans
        (mul_le_mul_of_nonneg_left (h.rad_le hm) (show (0:ℝ) ≤ 2 by norm_num))
      exact (mul_le_mul h₃ h₄ (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
    have h₂ : |(2*(i:ℝ)+1)*gam c^2*varL c (rad D m)| ≤ 2/D := by
      have hv := varL_bounds h.hc.2 hr.le
      have hv' := hv.1
      rw [abs_of_nonneg (by positivity)]
      have h₃ : (2*(i:ℝ)+1)*gam c^2 ≤ 2*m := by
        have h₄ : 2*(i:ℝ)+1 ≤ 2*m := by exact_mod_cast (show 2*i+1≤2*m by omega)
        exact (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ hg.le h.gam_le)).trans h₄
      refine (mul_le_mul h₃ hv.2 hv' (by positivity)).trans ?_
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (h.rad_sq hm) (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂,show 6/D = 4/D+2/D by ring]
  rw [sub_self,abs_zero]; positivity

theorem wt_lower (hm : 0 < m) (i : ℕ) : c^2/2 ≤ wt c (gam c) (rad D m) m i := by
  linarith only [(abs_le.mp (h.wt_bound hm i)).1,h.small.trans (min_le_left _ _)]

theorem wt_pos (hm : 0 < m) (i : ℕ) : 0 < wt c (gam c) (rad D m) m i :=
  (half_pos (sq_pos_of_pos h.hc.1)).trans_le (h.wt_lower hm i)

theorem wt_le (hm : 0 < m) (i : ℕ) : wt c (gam c) (rad D m) m i + gam c ≤ 1 := by
  have hx : c^2 + 2 * gam c = 1 := by unfold gam;ring
  linarith only [hx,(abs_le.mp (h.wt_bound hm i)).2,h.small.trans (min_le_right _ _)]

theorem budget_bound (hm : 0 < m) :
    budget (wt c (gam c) (rad D m) m) m / m ∈ Icc (c^2/2) 1 := by
  have hp : 0 < (m:ℝ) := by positivity
  rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp,mul_comm (c^2/2),one_mul,budget]
  let f := wt c (gam c) (rad D m) m
  have hl : (∑ _i ∈ Finset.range m, c^2/2) ≤ ∑ i ∈ Finset.range m, f i :=
    Finset.sum_le_sum (fun i _ => h.wt_lower hm i)
  have hu : (∑ i ∈ Finset.range m, f i) ≤ ∑ _i ∈ Finset.range m, (1:ℝ) :=
    Finset.sum_le_sum (fun i _ => (le_add_of_nonneg_right h.hγ.le).trans (h.wt_le hm i))
  simpa [f] using And.intro hl hu

end Good
end Planar.Z7P
