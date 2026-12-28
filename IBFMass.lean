import IBFGauge
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IBF
open Dimension NP NJ KY LD
variable {n : ℕ} {A B K : Set (Space n)} {p x y : Space n}
  {a b t u : ℝ} {ℓ : Dual n} {ω : Dir n}

variable {D : Set (Dual n)}

/-- Normalized support coordinates weigh directions by their n-th radial power. -/
def weight (K : Set (Space n)) : Measure (Dir n) :=
  (σ n).withDensity (fun ω => ENNReal.ofReal (OP.power K ω))

/-- The zero support stratum relative to the marked peak p. -/
def zeroMass (K : Set (Space n)) (p : Space n) : Measure (Dir n) :=
  (weight K).restrict (point K ⁻¹' patch K p univ)

theorem zero_finite (hn : 0<n) (hk : PR.Solid K) (h₀ : 0∈interior K) (p : Space n) :
    IsFiniteMeasure (zeroMass K p) := by
  haveI : IsFiniteMeasure (weight K) := isFiniteMeasure_withDensity_ofReal
    (OP.power_mass hn hk h₀).1.2
  unfold zeroMass
  infer_instance

theorem zero_ac (K : Set (Space n)) (p : Space n) : zeroMass K p ≪ σ n :=
  Measure.restrict_le_self.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

theorem power_measure (hn : 0<n) (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hA : IsCompact A) (hs : A ⊆ surf K) :
    weight K (point K ⁻¹' A) = ENNReal.ofReal ((n:ℝ)*volume.real (NI.cone A)) := by
  have hm := hA.measurableSet.preimage (point_continuous hk h₀).measurable
  have hnn : 0 ≤ᵐ[(σ n).restrict (point K ⁻¹' A)] OP.power K := by
    apply Eventually.of_forall
    intro ω
    exact pow_nonneg (inv_nonneg.mpr (gauge_nonneg _)) _
  rw [weight,withDensity_apply _ hm,
    ← ofReal_integral_eq_lintegral_ofReal (OP.power_mass hn hk h₀).1.integrableOn hnn,
    ← integral_indicator hm, ← power_cone hn hk h₀ hA hs]
  rfl

theorem patch_surf (K : Set (Space n)) (p : Space n) (D : Set (Dual n)) :
    patch K p D ⊆ surf K := by
  rintro x ⟨hx,ℓ,_,hl,_,he⟩
  exact ⟨hx,ℓ,hl,he⟩

theorem zero_apply (hk : PR.Solid K) (h₀ : 0∈interior K) (p : Space n)
    (D : Set (Dual n)) (S : Set (Dir n)) :
    zeroMass K p (nu K 0 ⁻¹' D ∩ S) = weight K ((point K ⁻¹' patch K p D) ∩ S) := by
  rw [zeroMass,Measure.restrict_apply' ((patch_compact hk.compact h₀ isClosed_univ p).measurableSet.preimage
    (point_continuous hk h₀).measurable)]
  apply measure_congr
  apply Eventually.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr
    (withDensity_absolutelyContinuous _ _))
  filter_upwards [patch_ae hk h₀ p D,patch_ae hk h₀ p univ] with ω hd hu
  apply propext
  change (ω ∈ ((nu K 0 ⁻¹' D ∩ S) ∩ (point K ⁻¹' patch K p univ)) ↔
    ω ∈ ((point K ⁻¹' patch K p D) ∩ S))
  simp only [Set.mem_inter_iff,Set.mem_preimage,hd,hu,Set.mem_univ,true_and]
  tauto

theorem zero_apply_normal (hn : 0<n) (hk : PR.Solid K) (h₀ : 0∈interior K)
    (p : Space n) (hD : IsClosed D) :
    zeroMass K p (nu K 0 ⁻¹' D) = ENNReal.ofReal ((n:ℝ)*volume.real (NI.cone (patch K p D))) := by
  have he := zero_apply hk h₀ p D univ
  rw [inter_univ,inter_univ] at he
  exact he.trans (power_measure hn hk h₀ (patch_compact hk.compact h₀ hD p) (patch_surf K p D))

theorem zero_cdf_pos (hn : 0<n) (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hp : p∈K) (hD : IsClosed D) (ha : a∈Ioc (0:ℝ) 1) :
    zeroMass K p (nu K 0 ⁻¹' D ∩ xi K p ⁻¹' Iic a) =
      zeroMass K p (nu K 0 ⁻¹' D) * ENNReal.ofReal (a^(n-1)) := by
  have he : xi K p ⁻¹' Iic a = point K ⁻¹' (cut p a '' K) :=
    Set.ext fun _ => xi_le hk h₀ hp ha.1.le
  have hsub := (cut_patch (D:=D) hk.convex hp ⟨ha.1.le,ha.2⟩).trans (patch_surf K p D)
  rw [zero_apply hk h₀,he,← preimage_inter,← cut_patch_eq hk.convex hp ha,
    power_measure hn hk h₀ ((patch_compact hk.compact h₀ hD p).image
      (cut_continuous p a)) hsub, zero_apply_normal hn hk h₀ p hD,
    cone_cut_mass hn hk h₀ hp hD ha,← ENNReal.ofReal_mul (by positivity)]
  ring_nf

theorem zero_cdf (hn : 1<n) (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hp : p∈K) (hD : IsClosed D) (ha : a∈Icc (0:ℝ) 1) :
    zeroMass K p (nu K 0 ⁻¹' D ∩ xi K p ⁻¹' Iic a) =
      zeroMass K p (nu K 0 ⁻¹' D) * ENNReal.ofReal (a^(n-1)) := by
  have hn' : 0<n := by omega
  rcases ha.1.eq_or_lt with h | h
  · subst a
    haveI := zero_finite hn' hk h₀ p
    have ht : Tendsto (fun t : ℝ => zeroMass K p (nu K 0 ⁻¹' D) *
        ENNReal.ofReal (t^(n-1))) (𝓝[>] (0:ℝ)) (𝓝 (zeroMass K p (nu K 0 ⁻¹' D) *
        ENNReal.ofReal ((0:ℝ)^(n-1)))) := by
      exact (ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_ofReal ((tendsto_id.mono_left nhdsWithin_le_nhds).pow (n-1))) (Or.inr (measure_ne_top _ _)))
    apply le_antisymm
    · apply ge_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with b hb hb'
      rw [← zero_cdf_pos hn' hk h₀ hp hD ⟨hb,le_of_lt hb'⟩]
      exact measure_mono (inter_subset_inter (Subset.refl _) (preimage_mono (Iic_subset_Iic.mpr
        (le_of_lt hb))))
    simp [zero_pow (by omega : n-1≠0)]
  exact zero_cdf_pos hn' hk h₀ hp hD ⟨h,ha.2⟩
end Planar.IBF
