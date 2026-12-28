import BDZAbsorb
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDZ
variable {w L R I E : ℝ} {d a r e J : ℕ → ℝ}

/-- Take the moving-body limit at each fixed truncation before
removing the truncation. No rate uniform in the cutoff is needed. -/
theorem transfer (hw : 0<w) (hR : 0≤R)
    (hr : Tendsto r atTop (𝓝 R)) (he : Tendsto e atTop (𝓝 0))
    (ht : ∀ᶠ j in atTop, 0≤e j ∧ a j ≤ r j*d j + e j ∧
      w*(d j)^2 ≤ a j + e j*(1+a j))
    (hJ : Tendsto J atTop (𝓝 I))
    {t q : ℕ → ℝ} (ht₀ : Tendsto t atTop (𝓝 0)) (hq₀ : Tendsto q atTop (𝓝 E))
    (h : ∀ᶠ k in atTop, ∃ u v : ℕ → ℝ, Tendsto u atTop (𝓝 (t k)) ∧
      Tendsto v atTop (𝓝 (q k)) ∧
      ∀ᶠ j in atTop, J j ≤ u j + (w*d j)*Real.sqrt (v j)) :
    I ≤ R*Real.sqrt E := by
  have aux (L : ℝ) (hL : R<L) : I ≤ L*Real.sqrt E := by
    rw [←zero_add (L*_)]
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (ht₀.add (hq₀.sqrt.const_mul L)) ?_
    filter_upwards [h] with k hk
    obtain ⟨u,v,hu,hv,hh⟩ := hk
    refine le_of_tendsto_of_tendsto hJ (hu.add (hv.sqrt.const_mul L)) ?_
    filter_upwards [hh,absorb hw hR hr he ht hL] with j hj ha
    exact hj.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha.le (Real.sqrt_nonneg _)))
  have hh : Tendsto (fun x : ℝ => x) (𝓝[>] R) (𝓝 R) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto (hh.mul_const (Real.sqrt E))
    (eventually_mem_nhdsWithin.mono fun x hx => aux x hx)

end Planar.BDZ
