import MKBasis
import MKPair
import MKMixture
import MTInterchange

/-! The linear case is equivalent to the usual probability moment problem on a compact interval. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

variable {i : ℕ} {w : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {μ : Measure ℝ}

theorem linear_probability (h : System I 1 w η k) (hr : Adm I R)
    (hm : mom I 1 w (η 0) R = 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Icc 0 (lastPoint I)) ∧
      EqOn R (bary I w μ) I := by
  obtain ⟨α,β,a,hα,hβ,ha,ha',he⟩ := hr.represent h.dom
  have nn (u : ℝ) : 0 ≤ a u := (ha' u).elim (fun e => e.ge) (fun hu => (h.dom.pos _ hu).le)
  obtain ⟨hi,hme⟩ := parts_swap h.dom hr h.wc (unit_weight h) hα hβ ha nn he
  have hv : mom I 1 w (η 0) R = ∫ t in I, w t * R t := by
    apply setIntegral_congr_fun h.dom.isOpen.measurableSet
    intro t ht
    simp only [h.unit _ ht,one_mul,pow_one,mul_comm (R t)]
  have hp (u) : 0 ≤ H I w (a u) := by
    rcases ha' u with e|e
    · rw [e,H_origin h.dom]
    exact (mid_mass_pos h e).le
  have hq (u) : squash (a u) ∈ Icc 0 (lastPoint I) := by
    rcases ha' u with e|e
    · simpa only [e,squash,zero_div] using
        (show (0:ℝ) ∈ Icc 0 (lastPoint I) from ⟨le_rfl,(last_pos h.dom).le⟩)
    have hu := squash_mem h.dom e
    exact ⟨hu.1.le,hu.2.le⟩
  have hH : Measurable (fun u => H I w (a u)) :=
    (H_regular h.dom h.wc (unit_weight h)).1.cont.measurable.comp ha
  have hS : Measurable (fun u => squash (a u)) := by unfold squash; fun_prop
  obtain ⟨μ,hP,hs,hint⟩ := pair_probability h.dom
    (mul_nonneg hα (left_mass_pos h).le) (mul_nonneg hβ (right_mass_pos h).le)
    hH hS hp hq hi (hme.symm.trans (hv.symm.trans hm))
  refine ⟨μ,hP,hs,fun t ht => ?_⟩
  rw [bary,hint _ (basis_cont h ht),mul_assoc α,mul_assoc β,basis_zero h ht,basis_last h ht,
    mul_one,(he t ht).2]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  exact (basis_interior h ht (ha' u)).symm

theorem linear_reduction (h : System I 1 w η k) (m : ℕ → ℝ) :
    (∃ R, Adm I R ∧ mom I 1 w (η 0) R = 1 ∧
      ∀ i ≤ k, mom I 1 w (η i) R = m i) ↔
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Icc 0 (lastPoint I)) ∧
      ∀ i ≤ k, (∫ x, dualTests I w η i x ∂μ) = m i := by
  constructor
  · rintro ⟨R,hr,h₀,hm⟩
    obtain ⟨μ,hμ,hs,he⟩ := linear_probability h hr h₀
    letI := hμ
    refine ⟨μ,hμ,hs,fun i hi => ?_⟩
    rw [← bary_moment h hs hi,← hm i hi]
    apply setIntegral_congr_fun h.dom.isOpen.measurableSet
    intro t ht
    simp only [he ht]
  · rintro ⟨μ,hμ,hs,hm⟩
    letI := hμ
    exact ⟨_,bary_adm h hs,bary_mass h hs,fun i hi => (bary_moment h hs hi).trans (hm i hi)⟩

end Planar.MT

