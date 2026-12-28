import Layer
import Core
import Mathlib.Analysis.Convex.Slope

/-! A quantile construction for planar level radii.
Concavity provides the order and left approximation of the secants.
The value at 1 need not be the left limit of the level radius. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar

private theorem strict_cdf_law {z : ℝ → ℝ}
    (hz : ∀ t ∈ Ioo (0:ℝ) 1, z t ∈ Icc (0:ℝ) 1)
    (hm : MonotoneOn z (Ioo (0:ℝ) 1))
    (hl : ∀ t ∈ Ioo (0:ℝ) 1, ∀ s < z t, ∃ y ∈ Ioo (0:ℝ) t, s < z y) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) ∧ (∀ t ∈ Ioo (0:ℝ) 1, cdfL μ t = z t) := by
  let E := fun s : ℝ => insert (1 : ℝ) {y | y ∈ Ioo (0:ℝ) 1 ∧ s < z y}
  let A := fun s : ℝ => sInf (E s)
  have h1 (s : ℝ) : 1 ∈ E s := mem_insert _ _
  have hn (s : ℝ) : (E s).Nonempty := ⟨1, h1 s⟩
  have h0 (s : ℝ) (y : ℝ) (hy : y ∈ E s) : 0 ≤ y := by
    rcases hy with rfl|hy
    · exact zero_le_one
    · exact hy.1.1.le
  have hb (s : ℝ) : BddBelow (E s) := ⟨0, fun y hy => h0 s y hy⟩
  have hmono : Monotone A := by
    intro s u hsu
    apply csInf_le_csInf (hb s) (hn u)
    intro y hy
    rcases hy with rfl|hy
    · exact h1 s
    · exact Or.inr ⟨hy.1,hsu.trans_lt hy.2⟩
  have hlt (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (s : ℝ) : A s < t ↔ s < z t := by
    rw [show A s = sInf (E s) by rfl, csInf_lt_iff (hb s) (hn s)]
    constructor
    · rintro ⟨y,hy,hyt⟩
      rcases hy with rfl|hy
      · exact (not_le_of_gt ht.2 hyt.le).elim
      · exact hy.2.trans_le (hm hy.1 ht hyt.le)
    · intro h
      obtain ⟨y,hy,hsy⟩ := hl t ht s h
      exact ⟨y, Or.inr ⟨⟨hy.1,hy.2.trans ht.2⟩,hsy⟩,hy.2⟩
  letI : IsProbabilityMeasure unitM := by
    constructor
    simp [unitM, Real.volume_Ioo]
  have hmA := hmono.measurable
  refine ⟨unitM.map A, isProbabilityMeasure_map hmA.aemeasurable, ?_, ?_⟩
  · rw [ae_map_iff hmA.aemeasurable
      (show MeasurableSet {t | t ∈ Icc (0:ℝ) 1} from measurableSet_Icc)]
    exact Eventually.of_forall fun s => ⟨le_csInf (hn s) (h0 s), csInf_le (hb s) (h1 s)⟩
  · intro t ht
    have e : (A ⁻¹' Iio t) ∩ Ioo 0 1 = Ioo 0 (z t) := by
      ext s
      change (A s < t ∧ 0 < s ∧ s < 1) ↔ (0 < s ∧ s < z t)
      rw [hlt t ht]
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans_le (hz t ht).2⟩⟩
    rw [cdfL, map_measureReal_apply hmA measurableSet_Iio,
      measureReal_restrict_apply' measurableSet_Ioo, e, Real.volume_real_Ioo,
      sub_zero, max_eq_left (hz t ht).1]

/-- A concave level radius has the representation 1-t Pr(A<t) throughout
the open unit interval. Atoms at 0 and 1 are allowed in the auxiliary law. -/
theorem profile_law {D : ℝ → ℝ} (hd : ConcaveOn ℝ (Icc (0:ℝ) 1) D)
    (h0 : D 0 = 1) (h1 : 0 ≤ D 1) (hu : ∀ t ∈ Ioo (0:ℝ) 1, D t ≤ 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, D t = 1 - t * cdfL μ t) := by
  let z := fun t : ℝ => (1 - D t) / t
  have hsec (x y : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1)
      (hxy : x ≤ y) : z x ≤ z y := by
    have h := hd.neg.secant_mono (left_mem_Icc.mpr zero_le_one)
      ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ hx.1.ne' hy.1.ne' hxy
    simpa only [Pi.neg_apply, h0, neg_sub_neg, sub_zero] using h
  have hm : MonotoneOn z (Ioo (0:ℝ) 1) :=
    fun x hx y hy hxy => hsec x y ⟨hx.1,hx.2.le⟩ ⟨hy.1,hy.2.le⟩ hxy
  have hz (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : z t ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr (hu t ht)) ht.1.le, ?_⟩
    apply (hsec t 1 ⟨ht.1,ht.2.le⟩ ⟨zero_lt_one,le_rfl⟩ ht.2.le).trans
    simpa only [z, div_one] using sub_le_self (1:ℝ) h1
  have hl (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (s : ℝ) (hs : s < z t) :
      ∃ y ∈ Ioo (0:ℝ) t, s < z y := by
    let d := (D 1 - D t) / (1-t)
    let g := fun y : ℝ => 1 - D t + d*(t-y) - s*y
    have hc : ContinuousAt g t := by unfold g; fun_prop
    have hp : 0 < g t := by
      simpa only [g, sub_self, mul_zero, add_zero] using
        sub_pos.mpr ((lt_div_iff₀ ht.1).mp hs)
    have hev : ∀ᶠ y in 𝓝[<] t, 0 < g y ∧ 0 < y ∧ y < t := by
      filter_upwards [(hc.eventually (eventually_gt_nhds hp)).filter_mono nhdsWithin_le_nhds,
        (eventually_gt_nhds ht.1).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
          with y hy hy' hy''
      exact ⟨hy,hy',hy''⟩
    obtain ⟨y,hy,hy0,hyt⟩ := hev.exists
    have ha : d ≤ (D t - D y)/(t-y) :=
      hd.slope_anti_adjacent ⟨hy0.le,(hyt.trans ht.2).le⟩
        (right_mem_Icc.mpr zero_le_one) hyt ht.2
    refine ⟨y,⟨hy0,hyt⟩,(lt_div_iff₀ hy0).mpr ?_⟩
    unfold g at hy
    linarith only [hy, (le_div_iff₀ (sub_pos.mpr hyt)).mp ha]
  obtain ⟨μ,hμ,hs,he⟩ := strict_cdf_law hz hm hl
  refine ⟨μ,hμ,hs,fun t ht => ?_⟩
  rw [he t ht, show z t = (1 - D t) / t by rfl, mul_div_cancel₀ _ ht.1.ne']
  ring

end Planar
