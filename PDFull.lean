import PDIntegral
import PBResult
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PD
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {s u v y c C r : ℝ} {f g : Space 2 → ℝ} {e : planeMap}
  {F G : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}
  {P : ℕ → Space 2} {D : ℕ → Set (Space 2)} {l d : ℕ → ℝ}
  {L : ℝ → ℝ} {j : ℕ}

def objective (s : ℝ) (L : ℝ → ℝ) :=
  (∫ y in Ioi (0:ℝ), weighted s L y)/(2*FG.J 2 s 0)

theorem full_price (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) (hd : ∀ j, 0<rate s F j)
    (hg : ∀ᶠ j in atTop, Matches s u v F P D l d r j (G j))
    (hl : Samples (testCost s u v F P D l d) L) (hb : Dominated s u v F G r C) :
    Tendsto (fun j => NA.cost s u v (M (F j)) (level (F j) u) (level (F j) v) (G j) /
      rate s F j) atTop (𝓝 (objective s L)) := by
  have hh := positive hs h hf hd hg hl hb
  have hu := PB.cap_limit hs h hf hd hg
  have hv := (hh.2.add hu).div_const 2
  have he : target 2 s^2=(FG.J 2 s 0)⁻¹ := by
    have hm := OT.target_normalization (by decide : 0<2) hs
    exact eq_inv_of_mul_eq_one_left hm
  rw [add_zero,he,inv_mul_eq_div,div_div, mul_comm (FG.J 2 s 0)] at hv
  refine hv.congr' ?_
  filter_upwards [integrable_price hs h hf hg] with j hj
  have h₀ := integral_add_compl (measurableSet_Ioi (a:=(0:ℝ))) hj
  rw [compl_Ioi] at h₀
  change ((∫ y in Ioi (0:ℝ), price s u v (F j) (G j) y)/rate s F j+
    (∫ y in Iic (0:ℝ), price s u v (F j) (G j) y)/rate s F j)/2 =
    ((∫ y, price s u v (F j) (G j) y)/2)/rate s F j
  rw [←add_div,h₀]
  ring

theorem transfer (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) (hd : ∀ j, 0<rate s F j)
    (hg : ∀ᶠ j in atTop, Law s (G j)) :
    Tendsto (fun j => NA.cost s u v (M (F j)) (level (F j) u) (level (F j) v) (G j) /
      rate s F j - BL.tv (F j) (G j)/rate s F j) atTop (𝓝 0) := by
  obtain ⟨B,hB,ρ,hρ,hc⟩ := NA.local_bound (by decide) hs h
  have he := (error_limit 2 s).comp hf
  have hu := he.sqrt.const_mul B
  rw [Real.sqrt_zero,mul_zero] at hu
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hu
  filter_upwards [hf.eventually (near_data 2 s),he.eventually_lt_const hρ,hg] with j hf' hj hg'
  simp only [Function.comp_apply]
  rw [←sub_div,abs_div,abs_of_pos (hd j),div_le_iff₀ (hd j)]
  change _ ≤ B*rate s F j*rate s F j
  rw [mul_assoc,←sq,OD.rate,Real.sq_sqrt hf'.2.le]
  exact (hc _ hf'.1 hj).2 _ hg'

theorem comparison (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) (hd : ∀ j, 0<rate s F j)
    (hg : ∀ᶠ j in atTop, Matches s u v F P D l d r j (G j))
    (hl : Samples (testCost s u v F P D l d) L) (hb : Dominated s u v F G r C) :
    Tendsto (fun j => BL.tv (F j) (G j)/rate s F j) atTop (𝓝 (objective s L)) := by
  have hu := (full_price hs h hf hd hg hl hb).sub
    (transfer hs h hf hd (hg.mono fun _ hj => hj.1))
  simpa only [sub_zero,sub_sub_cancel] using hu
end Planar.PD
