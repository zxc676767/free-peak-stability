import BPBase
import BLExtremal
import PRAffine
import CXRigid

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

def UniformBody (f : Space n → ℝ) :=
  ∃ K : Set (Space n), PR.Solid K ∧ M f * volume.real K = 1 ∧
    f = K.indicator (fun _ => M f)

theorem zero_mean (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    mean f = 0 ↔ information f =ᵐ[sampling f] 0 :=
  integral_eq_zero_iff_of_nonneg_ae (info_nn hf) (hf.moments hn hs).1

theorem mean_nonneg (hf : Law s f) : 0 ≤ mean f := integral_nonneg_of_ae (info_nn hf)

theorem uniform_iff (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    mean f = 0 ↔ UniformBody f := by
  rw [zero_mean hf hn hs]
  constructor
  · intro he
    letI := hf.sampling_prob
    have hh (t : ℝ) (ht : 0 ≤ t) : M f * volume.real (level f t) = 1 := by
      rw [← tilt_info hf,tilt,← integral_indicator (measurableSet_le (info_meas hf) measurable_const)]
      have hp : {x | information f x ≤ t}.indicator (fun x => Real.exp (information f x))
          =ᵐ[sampling f] (fun _ => (1:ℝ)) := by
        filter_upwards [he] with x hx
        simp [indicator,hx,ht]
      rw [integral_congr_ae hp]
      simp
    have hp := hh 0 le_rfl
    have hv : 0 < volume.real (level f 0) := pos_of_mul_pos_right
      (one_pos.trans_eq hp.symm) hf.M_eq.1.le
    have hK : PR.Solid (level f 0) := ⟨hf.level_compact _,hf.level_convex _,hv⟩
    refine ⟨_,hK,hp,?_⟩
    funext x
    by_cases hx : x ∈ level f 0
    · rw [indicator_of_mem hx]
      exact le_antisymm (hf.M_eq.2 x) (by simpa [level] using hx)
    rw [indicator_of_not_mem hx]
    apply le_antisymm _ (hf.nonneg x)
    by_contra! h
    have ht : 0 < max 1 (information f x) := zero_lt_one.trans_le (le_max_left _ _)
    have ht' : x ∈ level f (max 1 (information f x)) :=
      hf.level_iff.mpr ⟨h,le_max_right _ _⟩
    apply hx
    rw [← hf.level_eq ht hK.compact (PR.nested hf ht.le) (le_of_eq
      (mul_left_cancel₀ hf.M_eq.1.ne' ((hh _ ht.le).trans hp.symm)))]
    exact ht'
  rintro ⟨K,_,_,he⟩
  change ∀ᵐ x ∂sampling f, information f x = 0
  rw [sampling,ae_withDensity_iff hf.usc.measurable.ennreal_ofReal]
  filter_upwards with x hx
  have h1 := congrFun he x
  by_cases h : x ∈ K
  · rw [indicator_of_mem h] at h1
    simp only [information,h1,div_self hf.M_eq.1.ne',Real.log_one,Pi.zero_apply]
  rw [indicator_of_not_mem h] at h1
  exact (hx (by rw [h1,ENNReal.ofReal_zero])).elim

theorem region_ends (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hk : 0 < k) :
    Region n s k 0 = {0} ∧ Region n s k (Center.mu n s) = {sigma2 n s} := by
  obtain ⟨h₁,h₂⟩ := endpoints hn hs hk
  constructor
  · refine Subset.antisymm ?_ (singleton_subset_iff.mpr (show 0 ∈ Region n s k 0 from h₁))
    rintro _ ⟨f,hf,_,hm,rfl⟩
    change variance f = 0
    rw [variance,hm]
    have he := (zero_mean hf hn hs).mp hm
    refine integral_eq_zero_of_ae ?_
    filter_upwards [he] with x hx
    simp [hx]
  · refine Subset.antisymm ?_ (singleton_subset_iff.mpr (show sigma2 n s ∈ Region n s k (Center.mu n s) from h₂))
    rintro _ ⟨f,hf,_,hm,rfl⟩
    exact (hf.var_sharp hn hs).2.mpr hm

end Planar.BL
