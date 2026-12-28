import HGCorrected

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HI
open Dimension ND Ref BP BL PR
variable {n m : ℕ} {s c t u v a b r y y' : ℝ} {f g : Space n → ℝ}

variable {U V W : Set (Space n)} {z : Space n} {D q l M : ℝ}

/-- An exposed gap yields a whole translated copy of the interior set.
The endpoint follows by approach from below, so tangency costs no assumption. -/
theorem hull_volume (hW : IsCompact W) (hc : Convex ℝ W)
    (hU : U ⊆ W) (hz : z ∈ W) (p : Space n →ₗ[ℝ] ℝ)
    (hM : 0 < M) (hl : 0 < l) (h₁ : p z ≤ M+l)
    (h₂ : ∀ x ∈ U, -M ≤ p x) (h₃ : ∀ x ∈ V, p x ≤ p z - l) :
    (l/(2*M+l))^n * volume.real U ≤ volume.real (W \ V) := by
  have hd : 0 < 2*M+l := by positivity
  have hq : 0 < l/(2*M+l) := div_pos hl hd
  have hq' : l/(2*M+l) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have ht : Tendsto (fun t : ℝ => t^n * volume.real U) (𝓝[<] (l/(2*M+l)))
      (𝓝 ((l/(2*M+l))^n * volume.real U)) :=
    (show Continuous (fun t : ℝ => t^n * volume.real U) by fun_prop).continuousWithinAt
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hq)]
    with t ht' ht0
  have htp : 0 < t := ht0
  have htl : t < l/(2*M+l) := ht'
  have hm := (lt_div_iff₀ hd).mp htl
  rw [← shell_vol U ((1-t) • z) htp.le]
  refine measureReal_mono ?_ (measure_ne_top_of_subset diff_subset hW.measure_lt_top.ne)
  rintro y ⟨x,hx,rfl⟩
  refine ⟨hc hz (hU hx) (sub_nonneg.mpr (htl.le.trans hq')) htp.le (by ring),?_⟩
  intro hy
  have hh := h₃ _ hy
  simp only [map_add,map_smul,smul_eq_mul] at hh
  linarith only [hh,hm,mul_le_mul_of_nonneg_left h₁ htp.le,
    mul_le_mul_of_nonneg_left (h₂ x hx) htp.le]

theorem hull_gap (hW : IsCompact W) (hc : Convex ℝ W)
    (hU : U ⊆ W) (hz : z ∈ W) (p : Space n →ₗ[ℝ] ℝ)
    (hM : 0 < M) (hl : 0 < l) (h₁ : p z ≤ M+l)
    (h₂ : ∀ x ∈ U, -M ≤ p x) (h₃ : ∀ x ∈ V, p x ≤ p z - l)
    (hv : 0 < volume.real U) (hn : 0 < n) (hq : 0 ≤ q) (hu : q < 1)
    (hvol : volume.real (W \ V) ≤ q^n * volume.real U) :
    l ≤ 2*M*q/(1-q) := by
  have hpow := le_of_mul_le_mul_right
    ((hull_volume hW hc hU hz p hM hl h₁ h₂ h₃).trans hvol) hv
  have h : l/(2*M+l) ≤ q := by
    by_contra! he
    exact (not_lt.mpr hpow) (pow_lt_pow_left₀ he hq hn.ne')
  have h' := (div_le_iff₀ (by positivity : 0 < 2*M+l)).mp h
  rw [le_div_iff₀ (sub_pos.mpr hu)]
  linarith only [h']
end Planar.HI
