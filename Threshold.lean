import Sharp

noncomputable section
open MeasureTheory Set
namespace Planar

/-- The threshold represents actual attainment in the probability class,
    excluding endpoint laws with zero defect. -/
theorem threshold_iff {q r : ℝ} (hq : 0 < q) (hr : r < 1) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) ∧ momR μ q = r ∧
      0 < momH μ q ∧ momW μ q = sharpC q * momH μ q ^ 2) ↔
    xi q / (q * (1-xi q)) ≤ r := by
  rw [← cutoff_feasible_iff hq hr]
  constructor
  · rintro ⟨μ,hμ,hs,he,hH,hw⟩
    letI := hμ
    obtain h|⟨c,hc,hb,hz⟩ := (aux_equality hs hq).mp hw
    · exact (hH.ne' ((momH_eq_zero_iff hs hq).mpr h)).elim
    refine ⟨c,hc,hb,?_⟩
    rw [← rho_congr (f := cdfL μ) (g := fun t => c * hinge (xi q) t) q hz, layer_R hs hq,he]
  · rintro ⟨c,hc,hb,he⟩
    obtain ⟨μ,hμ,hs,hz⟩ := scaled_hinge_law (xi_mem hq) hc hb
    letI := hμ
    refine ⟨μ,hμ,hs,?_,?_,(aux_equality hs hq).mpr (Or.inr ⟨c,hc,hb,hz⟩)⟩
    · have hz' := rho_congr (f := cdfL μ) (g := fun t => c * hinge (xi q) t) q hz
      rw [layer_R hs hq, he] at hz'
      linarith
    · rw [(hinge_moments hs hq hz).1]
      have hx := (xi_mem hq).1
      positivity

/-- The *auxiliary* equality at two distinct exponents forces the endpoint law.
    In contrast, determinant equality for one exponent will propagate. -/
theorem two_exponents {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) {q r : ℝ} (hq : 0 < q) (hl : q < r)
    (he : momW μ q = sharpC q * momH μ q ^ 2)
    (he' : momW μ r = sharpC r * momH μ r ^ 2) :
    ∀ᵐ t ∂μ, t = 0 ∨ t = 1 := by
  have hr := hq.trans hl
  obtain h|⟨c,hc,_,hz⟩ := (aux_equality hs hq).mp he
  · exact h
  obtain h|⟨d,_,_,hz'⟩ := (aux_equality hs hr).mp he'
  · exact h
  have hu := hinge_knot_lt (d := d) hq hl hc
  rw [← hz _ (xi_mem hr), ← hz' _ (xi_mem hr)] at hu
  exact (lt_irrefl _ hu).elim

end Planar
