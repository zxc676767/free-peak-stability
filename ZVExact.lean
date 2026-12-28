import ZVResult
import XVGlobal
import ZTSymmetry
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZV
open Ref PC
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


variable {S V A : ℕ → Set (Space (m+2))} {δ : ℕ → ℝ}

theorem little (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, l j∈Ioo (0:ℝ) (d j)) (m : ℕ) :
    Tendsto (fun j => (l j)^(m+2)/d j) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => d j^(m+1)) atTop (𝓝 0) := by
    simpa using hd'.pow (m+1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro j; exact div_nonneg (pow_nonneg (hl j).1.le _) (hd j).le
  intro j
  rw [div_le_iff₀ (hd j),←pow_succ]
  exact pow_le_pow_left₀ (hl j).1.le (hl j).2.le _

theorem normalized (hd : ∀ j, 0<d j) (hl : ∀ j, 0<l j) (hE : 0<E)
    (he : Tendsto (fun j => Planar.V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E))
    (hD : Tendsto (fun j => FP.dist s (G j)/(l j*d j)) atTop
      (𝓝 (QC.best Y F * XT.spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0))))) :
    Tendsto (fun j => FP.dist s (G j)/Real.sqrt (Planar.V.errorV s (G j))) atTop
      (𝓝 ((QC.best Y F / volume.real Y * XV.rate (m+2) s)/Real.sqrt E)) := by
  rw [XV.rate,show QC.best Y F/volume.real Y*(XT.spread (m+2) s/(2*FG.J (m+2) s 0)) =
      QC.best Y F*XT.spread (m+2) s/(2*(volume.real Y*FG.J (m+2) s 0)) by
    rw [div_mul_div_comm];congr 1;ring]
  refine (hD.div he.sqrt (Real.sqrt_pos.mpr hE).ne').congr' ?_
  filter_upwards [he.eventually_const_lt hE] with j hj
  have hv : 0<Planar.V.errorV s (G j) :=
    lt_of_not_ge fun ha => not_le_of_gt hj (div_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _))
  simp only [Pi.div_apply]
  rw [Real.sqrt_div hv.le,Real.sqrt_sq (mul_pos (hl j) (hd j)).le]
  have hp := mul_pos (hl j) (hd j)
  have hb := Real.sqrt_pos.mpr hv
  field_simp

theorem odd (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hlittle : Tendsto (fun j => (l j)^(m+2)/d j) atTop (𝓝 0))
    (hY : ∀ y∈Y, -y∈Y) (hF : ∀ᵐ ω ∂σ (m+2), F (-ω) = -F ω) :
    Tendsto (fun j => FP.dist s (G j)/(l j*d j)) atTop
      (𝓝 (QC.best Y F * XT.spread (m+2) s / (2*(volume.real Y*FG.J (m+2) s 0)))) ∧
    ∃ g : ℕ → Space (m+2) → ℝ,
      (∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s) ∧
      Tendsto (fun j => ∫ y, |XU.density (G j) (g j) (l j*d j) y -
        XT.profile (m+2) s (QC.best Y F) y|) atTop (𝓝 0) := by
  obtain ⟨h₀,x,hbest⟩ := ZT.symmetry hk hz hf hr hd hd' hY hF
  exact matched hk hz hf hr hd hd' hl hl' hs hG hlittle h₀ hbest

end Planar.ZV
