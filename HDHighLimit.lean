import HDResidual

/-! The upper endpoint's variance deficit at fixed fractional mean.
The cutoff and mean equations are imposed only eventually. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Planar.HD
open BP
variable {θ : ℝ} {n : ℕ} {c : ℕ → ℝ}

def leading (θ : ℝ) (n : ℕ) :=
  θ*(1-θ)/Real.sqrt (2*Real.pi)*(n:ℝ)^(3/2:ℝ) *
    Real.exp (-(n:ℝ)*(-θ-Real.log (1-θ)))

theorem leading_eq (θ : ℝ) (hn : 0 < n) :
    leading θ n = θ*(n:ℝ)*scale (1-θ) n := by
  rw [leading,scale,show (3/2:ℝ) = 1+1/2 by norm_num,
    Real.rpow_add (by positivity : 0 < (n:ℝ)),Real.rpow_one,decay,
    show -(n:ℝ)*(-θ-Real.log (1-θ)) = -(1-θ-1-Real.log (1-θ))*(n:ℝ) by ring]
  ring

theorem leading_zero (ht : θ ∈ Ioo (0:ℝ) 1) : Tendsto (leading θ) atTop (𝓝 0) := by
  have hd := decay_pos (show 1-θ ∈ Ioo (0:ℝ) 1 from ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩)
  have hi := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/2) _ hd).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (θ*(1-θ)/Real.sqrt (2*Real.pi))
  rw [mul_zero] at hi
  apply hi.congr'
  filter_upwards with n
  simp only [Function.comp_apply,leading,decay]
  ring_nf

theorem high_deficit (ht : θ ∈ Ioo (0:ℝ) 1)
    (hp : ∀ᶠ n : ℕ in atTop, 0 < c n)
    (he : ∀ᶠ n : ℕ in atTop, avg n (BP.high 0 (c n)) = θ*(n:ℝ)) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) - var n (BP.high 0 (c n)) = θ*n*r n (c n) ∧
      0 < (n:ℝ) - var n (BP.high 0 (c n)) := by
  filter_upwards [hp,he,eventually_gt_atTop 0] with n hc h hn
  rw [(high_formula n hc).2,h,sub_sub_cancel]
  exact ⟨rfl,mul_pos (mul_pos ht.1 (Nat.cast_pos.mpr hn)) (r_pos n hc)⟩

theorem high_limit (ht : θ ∈ Ioo (0:ℝ) 1)
    (hp : ∀ᶠ n : ℕ in atTop, 0 < c n)
    (he : ∀ᶠ n : ℕ in atTop, avg n (BP.high 0 (c n)) = θ*(n:ℝ)) :
    Tendsto (fun n : ℕ => ((n:ℝ)-var n (BP.high 0 (c n))) /
      (θ*(1-θ)/Real.sqrt (2*Real.pi)*(n:ℝ)^(3/2:ℝ) *
      Real.exp (-(n:ℝ)*(-θ-Real.log (1-θ))))) atTop (𝓝 1) ∧
    (∀ᶠ n : ℕ in atTop, 0 < (n:ℝ)-var n (BP.high 0 (c n))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)-var n (BP.high 0 (c n))) atTop (𝓝 0) := by
  have hh := high_deficit ht hp he
  have ht' : Tendsto (fun n : ℕ => ((n:ℝ)-var n (BP.high 0 (c n))) / leading θ n)
      atTop (𝓝 1) := by
    apply (r_asymptotic ht hp he).congr'
    filter_upwards [hh,eventually_gt_atTop 0] with n h hn
    rw [h.1,leading_eq θ hn,mul_div_mul_left _ _ (mul_pos ht.1 (Nat.cast_pos.mpr hn)).ne']
  refine ⟨ht',hh.mono fun _ h => h.2,?_⟩
  have hz := ht'.mul (leading_zero ht)
  rw [mul_zero] at hz
  apply hz.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos : 0 < leading θ n := by
    rw [leading_eq θ hn]
    exact mul_pos (mul_pos ht.1 (Nat.cast_pos.mpr hn)) (scale_pos (sub_pos.mpr ht.2) hn)
  exact div_mul_cancel₀ _ hpos.ne'

end Planar.HD
