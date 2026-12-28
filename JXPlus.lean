import JXEnds
import JXAtoms
import Plus

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}

/-- Exact auxiliary law for the maximizing W model. -/
def plusLaw (p b : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 0 +
    ((volume : Measure ℝ).restrict (Ioo b 1)).withDensity
      (fun t => ENNReal.ofReal (((1-p)/(1-b))*b/t^2))

theorem plus_law (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    IsProbabilityMeasure (plusLaw p b) ∧
    (∀ᵐ t ∂plusLaw p b, t ∈ Icc (0:ℝ) 1) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, cdfL (plusLaw p b) t = zPlus p b t := by
  have hd := sub_pos.mpr hb.2
  have h₀ := sub_pos.mpr hp.2
  have hw : (1/(1-b))*(1-b) = 1 := div_mul_cancel₀ _ hd.ne'
  obtain ⟨ν,hν,hS,hz⟩ := scaled_hinge_law hb (one_div_pos.mpr hd) hw.le
  have e : plusLaw p b = ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal (1-p) • ν := by
    rw [plusLaw,reciprocal_density hS hb (one_div_pos.mpr hd) hw.le hz,mixed,hw,
      sub_self,ENNReal.ofReal_zero,zero_smul,add_zero,← withDensity_smul' _ _
        (ENNReal.ofReal_ne_top)]
    congr 1
    apply withDensity_congr_ae
    filter_upwards with t
    rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul h₀.le]
    congr 1
    ring
  rw [e]
  refine ⟨⟨?_⟩,?_,?_⟩
  · simp [← ENNReal.ofReal_add hp.1 h₀.le]
  · rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simp [ae_dirac_eq]) _,Measure.ae_smul_measure hS _⟩
  · intro t ht
    have hf (z : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
        (ENNReal.ofReal z • P) (Iio t) ≠ ∞ := by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [cdfL,measureReal_add_apply (hf p (Measure.dirac 0)) (hf (1-p) ν),
      measureReal_ennreal_smul_apply,
      measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal hp.1,ENNReal.toReal_ofReal h₀.le,
      hz t ht,zPlus]
    simp [Measure.real,indicator_apply,ht.1]
    ring

theorem plus_unique (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, Dplus p b t = 1-t*cdfL μ t) :
    μ = plusLaw p b ∧ μ.real {0} = p ∧ μ.real {1} = 0 := by
  obtain ⟨hi,hS,hz⟩ := plus_law hp hb
  have hu := auxiliary_unique hs hS he (fun t ht => by rw [hz t ht,Dplus_as_z p b ht.1])
  rw [hu]
  have hl : Tendsto (cdfL (plusLaw p b)) (𝓝[>] 0) (𝓝 p) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hb.1).filter_mono
      nhdsWithin_le_nhds] with t ht htb
    rw [hz t ⟨ht,htb.trans hb.2⟩,zPlus_left p ht htb.le]
  have h0 : (plusLaw p b).real (Iic 0) = (plusLaw p b).real {0} := by
    apply measureReal_congr
    filter_upwards [hS] with t ht
    exact propext ⟨fun h => le_antisymm h ht.1,fun h => (show t = 0 from h).le⟩
  refine ⟨rfl,h0 ▸ tendsto_nhds_unique (cdf_right _ _) hl,?_⟩
  rw [← hu]
  have hc : ContinuousAt (fun t => (Dplus p b t - 1 + t)/t) 1 :=
    (((Dplus_continuous p b).continuousAt.sub continuousAt_const).add continuousAt_id).div
      continuousAt_id one_ne_zero
  have hh := tendsto_nhds_unique (auxiliary_atoms hs he).2
    (hc.continuousWithinAt (s:=Iio (1:ℝ)))
  simpa [Dplus_terminal p hb] using hh

end Planar.JX
