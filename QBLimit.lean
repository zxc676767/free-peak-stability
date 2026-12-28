import QBScale

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.QB
variable {β : ℝ} {r N k : ℕ}


theorem Rate.e_limit (h : Rate r β) :
    Tendsto (fun n : ℕ => (E r β n n:ℝ)/n) atTop (𝓝 ((r:ℝ)*β-1/72)) := by
  have hc : Tendsto (fun _ : ℕ => (r:ℝ)*β-1/72) atTop (𝓝 ((r:ℝ)*β-1/72)) :=
    tendsto_const_nhds
  have hl := hc.sub ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 1)
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hc
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by positivity),sub_mul, div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    linarith only [(h.remainder n).2]
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀ (by positivity)]
  linarith only [(h.remainder n).1]

theorem Rate.d_limit (h : Rate r β) :
    Tendsto (fun n : ℕ => Real.sqrt n/D r β n) atTop (𝓝 (1/2)) := by
  have hc : Tendsto (fun _ : ℕ => (r:ℝ)*β) atTop (𝓝 ((r:ℝ)*β)) := tendsto_const_nhds
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := (ht.const_div_atTop 4).sqrt.add
    ((((hc.sub h.e_limit).const_mul 18).sub (ht.const_div_atTop (1/2))).sqrt)
  have he : Real.sqrt 0 + Real.sqrt (18*((r:ℝ)*β-((r:ℝ)*β-1/72))-0) = 1/2 := by
    rw [Real.sqrt_zero,zero_add]
    apply (Real.sqrt_eq_iff_eq_sq (by ring_nf;norm_num) (by norm_num)).mpr
    ring
  rw [he] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change Real.sqrt (4/(n:ℝ)) +
    Real.sqrt (18*((r:ℝ)*β-(E r β n n:ℝ)/n)-(1/2)/(n:ℝ)) = _
  have hx : 18*((r:ℝ)*β-(E r β n n:ℝ)/n)-(1/2)/(n:ℝ) =
      (18*((r:ℝ)*β*n-E r β n n)-1/2)/(n:ℝ) := by field_simp;ring
  rw [hx, Real.sqrt_div' _ (Nat.cast_nonneg _), Real.sqrt_div' _ (Nat.cast_nonneg _),
    show Real.sqrt 4 = 2 by exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num), ← add_div]
  change X r β n / Real.sqrt n = Real.sqrt n / D r β n
  rw [D]
  have hs : 0 < Real.sqrt n := by positivity
  have hp := X_pos r β n
  field_simp
  linarith only [congrArg (fun x => X r β n*x) (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n))]

end Planar.QB
