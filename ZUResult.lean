import ZUUniform
import ZUGeometry
import ZUScalar

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZU
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s u d₀ y z : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {f : Space (m+2) → ℝ}
  {d l a b : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

/-- Exact pointwise first-order loss when the homothety is anchored at
the median cut and the translation is corrected by a fixed vector. -/
theorem delta_limit (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (x : Space (m+2)) (hy : 0<y) :
    Tendsto (fun j => delta (level (G j) y) (model s (l j) (d j) (G j) x y)/(l j*d j))
      atTop (𝓝 (T s y^(m+2) * |(T s y)⁻¹-(T s (XT.cut (m+2) s))⁻¹| * QC.cost Y F 0 x)) := by
  have ht := (XT.cut_spec hs).1
  by_cases he : y=XT.cut (m+2) s
  · subst y
    rw [sub_self,abs_zero,mul_zero,zero_mul]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    dsimp only
    rw [raw_exact _ _ _ (hl j) (hd j) ht ht,observed_same,mul_zero]
  have h := observed_limit hk hz hf hr hd hd' hl hG x hy ht he
  have hv := (((rad_limit s y hl').pow (m+2)).mul (shift_limit s hl' hy ht).abs).mul h
  exact hv.congr' (Eventually.of_forall fun j =>
    (raw_exact (G j) s x (hl j) (hd j) hy ht).symm)

/-- The signed mass difference vanishes to first order for a centered trace. -/
theorem volume_limit (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (x : Space (m+2)) (hy : 0<y) (h₀ : (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0) :
    Tendsto (fun j => (volume.real (level (G j) y) -
      volume.real (model s (l j) (d j) (G j) x y))/(l j*d j)) atTop (𝓝 0) := by
  have ht := (XT.cut_spec hs).1
  have h := drift_limit hk hz hf hr hd hd' hl hG hy ht h₀
  have hv := (((rad_limit s y hl').pow (m+2)).mul (shift_limit s hl' hy ht)).mul h
  rw [mul_zero] at hv
  exact hv.congr' (Eventually.of_forall fun j =>
    (volume_exact (G j) s x (hl j) (hd j) hy ht).symm)

/-- A single majorant that works down to zero height and out to infinity. -/
theorem envelope (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (x : Space (m+2)) :
    ∃ C>0, ∀ᶠ j in atTop, ∀ y>0, delta (level (G j) y)
      (model s (l j) (d j) (G j) x y)/(l j*d j) ≤ C*(1+T s y^(m+2)) := by
  obtain ⟨L,hL,hb⟩ := uniform hk hz hf hr hd hd' hl hG x
  have ht := (XT.cut_spec hs).1
  have htp := T_pos s ht
  refine ⟨3^(m+2)*(1+(T s (XT.cut (m+2) s))⁻¹)*L,by positivity,?_⟩
  filter_upwards [hb,hl'.eventually_lt_const one_pos] with j hj hu
  intro y hy
  have hh := rad_pos s (hl j) hy
  rw [raw_exact _ _ _ (hl j) (hd j) hy ht,mul_right_comm _ L]
  exact (mul_le_mul_of_nonneg_left (hj y _ hy ht)
    (mul_nonneg (pow_nonneg hh.le _) (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (prefactor (by omega) s (hl j) hu.le hy ht) hL.le)

end Planar.ZU
