import QEMotion
import LUResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QE
open PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NJ OQ OX
variable {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {d l a₀ b₀ : ℕ → ℝ} {E : ℝ} {R₀ : ℕ → Trial m}
  {F : Dir (m+2) → ℝ}

theorem normalized_lower (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hi : PC.Nonaffine Y F)
    (hr : Recovery Y 0 2 F E d R₀) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R₀ j).A (R₀ j).B + l j • ((2:ℝ) • (R₀ j).B))
    (hE : 0<E) (he : Tendsto (fun j => Planar.V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E)) :
    0 < probe (m+2) s * (QC.best Y F / volume.real Y * PC.window s) / Real.sqrt E ∧
    probe (m+2) s * (QC.best Y F / volume.real Y * PC.window s) / Real.sqrt E ≤
      liminf (fun j => FP.dist s (G j)/Real.sqrt (Planar.V.errorV s (G j))) atTop := by
  have hn : 0<m+2 := by omega
  have hv : (volRadius Y)^(m+2) = volume.real Y := by
    rw [volRadius,one_div,Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne']
  have hp := div_pos (best_pos hk hz hf hi hr hd hd' hl hl' hG) hk.pos
  have hp' := probe_pos hn hs
  have hw := PC.window_pos s
  have hs' := Real.sqrt_pos.mpr hE
  refine ⟨div_pos (mul_pos hp' (mul_pos hp hw)) hs',?_⟩
  obtain ⟨C,_,hc⟩ := LU.global_dist hn hs
  have he' : ∀ᶠ j in atTop, 0<Planar.V.errorV s (G j) := by
    filter_upwards [he.eventually_const_lt hE] with j hj
    exact lt_of_not_ge fun ha => not_le_of_gt hj (div_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _))
  have hu : ∀ᶠ j in atTop, FP.dist s (G j)/Real.sqrt (Planar.V.errorV s (G j)) ≤ C := by
    filter_upwards [hG,he'] with j hj hj'
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hj')).mpr (hc _ hj.1)
  have hb : Tendsto (fun b : ℝ => b) (𝓝[<] (QC.best Y F / volume.real Y))
      (𝓝 (QC.best Y F / volume.real Y)) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (((hb.mul_const (PC.window s)).const_mul (probe (m+2) s)).div_const _) ?_
  filter_upwards [hb.eventually_const_lt hp,self_mem_nhdsWithin] with b hb₁ hb₂
  have hlo := lower hk hz hf hb₁ (by rw [hv]; exact hb₂) hr hd hd' hl hl' hs hG
  apply le_of_forall_lt_imp_le_of_dense
  intro r hlt
  have hv₁ := tendsto_const_nhds (x:=probe (m+2) s * (b*PC.window s)) |>.div he.sqrt hs'.ne'
  refine le_liminf_of_le (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge ?_
  filter_upwards [hlo,hv₁.eventually_const_lt hlt,he'] with j hj hr' hj'
  refine hr'.le.trans ?_
  simp only [Pi.div_apply]
  rw [Real.sqrt_div (le_of_lt hj'), Real.sqrt_sq (mul_pos (hl j) (hd j)).le,
    div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right hj (Real.sqrt_nonneg _)

end Planar.QE
