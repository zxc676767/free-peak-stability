import ODPoint
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

open JS LU JGTV ND Ref LK LP NA
variable {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}

variable {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}


variable {x : ℕ → Space 2} {a b₁ : ℕ → Dual 2 → ℝ} {U₁ : Dual 2 → ℝ}

theorem repair_limit (hg : closeTo K G) (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (ha : Sweep a U) (hb : Sweep b₁ U₁)
    (hx : ∀ᶠ j in atTop, x j ∈ slice (G j) (δ j) (b₁ j))
    (hz : Tendsto x atTop (𝓝 z))
    (hcontact : ∀ p : Dual 2, p z=supVal K.body p → U₁ p≤U p) :
    Sweep (repair G δ x a) U := by
  have hh := base_sweep hg
  refine ⟨?_,?_,?_⟩
  · intro j
    have h₁ := hh.1 j
    have h₂ := ha.1 j
    unfold repair
    fun_prop
  · intro j p r hr
    rw [repair,repair,ha.2.1 _ _ _ hr,OC.sup_smul (solid _) p hr,
      ContinuousLinearMap.smul_apply,smul_eq_mul,mul_max_of_nonneg _ _ hr.le,
      ← mul_div_assoc,mul_sub]
  intro l hl q p hq
  have h₁ := ha.2.2 l hl q p hq
  have h₂ := hb.2.2 l hl q p hq
  have h₃ := hh.2.2 l hl q p hq
  have ht' := ht.comp hl.tendsto_atTop
  have h₄ := OA.apply_limit hq (hz.comp hl.tendsto_atTop)
  have hx' := hl.tendsto_atTop.eventually hx
  by_cases hc : p z=supVal K.body p
  · have hi := h₁.max h₂
    rw [max_eq_left (hcontact p hc)] at hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ hi
      (Eventually.of_forall fun _ => le_max_left _ _) ?_
    filter_upwards [hx'] with j hj
    exact max_le_max le_rfl ((div_le_iff₀' (hd _)).mpr (sub_le_iff_le_add'.mpr (hj _)))
  have hc' : p z≤supVal K.body p := by
    have hi := h₃.add (ht'.mul h₂)
    rw [zero_mul,add_zero] at hi
    exact le_of_tendsto_of_tendsto h₄ hi (hx'.mono fun _ hj => hj _)
  have hi := h₃.add (ht'.mul h₁)
  rw [zero_mul,add_zero] at hi
  refine h₁.congr' ?_
  filter_upwards [h₄.eventually_lt hi (lt_of_le_of_ne hc' hc)] with j hj
  exact (max_eq_left ((div_le_iff₀' (hd _)).mpr (sub_le_iff_le_add'.mpr hj.le))).symm

end Planar.OD
