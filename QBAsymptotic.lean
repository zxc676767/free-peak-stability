import QBNormal

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r k j t : ℕ}


theorem Rate.ratio_limit (h : Rate r β) :
    Tendsto (fun j => (N j:ℝ)/(L r β j)^2) atTop (𝓝 (1/(r*β))) := by
  have hr := h.r_pos
  have hp := h.pos
  apply ((B_main hr).div_const ((r:ℝ)*β)).congr'
  filter_upwards with j
  have hb := h.B_pos j
  rw [h.L_sq]
  field_simp
  ring

theorem Rate.e_scaled (h : Rate r β) :
    Tendsto (fun j => (e r β j:ℝ)/(L r β j)^2) atTop (𝓝 (1-1/(72*r*β))) := by
  have hr := h.r_pos
  have hp := h.pos
  have ht := (h.e_limit.comp N_tendsto).mul h.ratio_limit
  rw [show ((r:ℝ)*β-1/72) * (1/(r*β)) = 1-1/(72*r*β) by field_simp;ring] at ht
  apply ht.congr'
  filter_upwards with j
  change (e r β j:ℝ)/N j * ((N j:ℝ)/(L r β j)^2) = _
  have hn := N_pos j
  field_simp

theorem Rate.u_limit (h : Rate r β) :
    Tendsto (fun j => Real.sqrt (e r β j:ℝ)/L r β j) atTop (𝓝 (u r β)) := by
  apply h.e_scaled.sqrt.congr'
  filter_upwards with j
  rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq (h.L_pos j).le]

theorem Rate.v_limit (h : Rate r β) :
    Tendsto (fun j => c r β j/L r β j) atTop (𝓝 (v r β)) := by
  have ht := (h.d_limit.comp N_tendsto).mul h.ratio_limit.sqrt
  rw [show 1/2 * Real.sqrt (1/(r*β)) = v r β by
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one,v]
    ring] at ht
  apply ht.congr'
  filter_upwards with j
  change Real.sqrt (N j)/D r β (N j) * Real.sqrt ((N j:ℝ)/(L r β j)^2) = _
  rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq (h.L_pos j).le,div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg _),c,div_div]

end Planar.QB
