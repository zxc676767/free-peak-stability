import MKBary

/-! Linear moments transfer to the compact interval, including the normalizing moment. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

variable {i : ℕ} {w : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {μ : Measure ℝ}

theorem bary_moment (h : System I 1 w η k) [IsFiniteMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 (lastPoint I)) (hi : i ≤ k) :
    mom I 1 w (η i) (bary I w μ) = ∫ x, dualTests I w η i x ∂μ := by
  let φ (t x : ℝ) := (η i t * w t) * basis I w t x
  let ν := volume.restrict I
  have hm := h.dom.isOpen.measurableSet
  have hφ : Integrable (Function.uncurry φ) (ν.prod μ) := by
    have h₁ := ((h.cont i hi).mul h.wc).aestronglyMeasurable (μ:=volume) hm
    have h₂ := (compact_int hs (transform_cont h.dom h.wc (unit_weight h))).aemeasurable
    have h₃ : Measurable (fun z : ℝ × ℝ => project z.2 z.1) := by
      unfold project; fun_prop
    have hM : AEStronglyMeasurable (Function.uncurry φ) (ν.prod μ) :=
      h₁.fst.mul ((h₃.aemeasurable.div h₂.snd).aestronglyMeasurable)
    refine (integrable_prod_iff hM).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem hm] with t ht
      exact (compact_int hs (basis_cont h ht)).const_mul (η i t * w t)
    apply (h.mom_int hi (bary_adm h hs)).norm.congr
    filter_upwards [ae_restrict_mem hm] with t ht
    have e : (∫ x, ‖φ t x‖ ∂μ) = |η i t * w t| * bary I w μ t := by
      rw [bary,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      unfold φ
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg
        (show 0 ≤ basis I w t x from (basis_adm h hx).nn t ht)]
    change ‖η i t * bary I w μ t ^ 1 * w t‖ = ∫ x, ‖φ t x‖ ∂μ
    rw [e,pow_one,mul_right_comm,Real.norm_eq_abs,abs_mul,abs_of_nonneg ((bary_adm h hs).nn t ht)]
  calc
    _ = ∫ t, ∫ x, φ t x ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards with t
      unfold φ bary
      rw [integral_const_mul]
      ring
    _ = ∫ x, ∫ t, φ t x ∂ν ∂μ := integral_integral_swap (f:=φ) hφ
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [dualTests,transform,← integral_div]
      apply integral_congr_ae
      filter_upwards with t
      unfold φ basis
      rw [mul_div_assoc]

theorem bary_mass (h : System I 1 w η k) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 (lastPoint I)) :
    mom I 1 w (η 0) (bary I w μ) = 1 := by
  rw [bary_moment h hs (Nat.zero_le k)]
  have he : dualTests I w η 0 =ᵐ[μ] fun _ => 1 := hs.mono fun _ hx => dual_unit h hx
  rw [integral_congr_ae he,integral_const,measureReal_univ_eq_one,one_smul]

end Planar.MT

