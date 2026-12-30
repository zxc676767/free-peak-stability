import Z8BSupport
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8B
open Dimension ND CX BP

variable {n : ℕ} {a y : ℝ}

def roof (n : ℕ) (a t : ℝ) := a * BP.low 0 (1/(n:ℝ)) t + 1

theorem roof_arc (hn : 0 < n) (ha : 0 < a) : Arc 0 (roof n a) := by
  exact add_arc ((low_arc 0 (by positivity : 0 < 1/(n:ℝ))).mul ha) zero_le_one

theorem roof_above {t : ℝ} (ht : 1/(n:ℝ) ≤ t) :
    roof n a t = 1+a/(n:ℝ) := by
  simp only [roof,BP.low,Ref.T,if_true,min_eq_right ht]
  ring

theorem roof_below (hy : y ≤ 1) :
    roof n a (y/(n:ℝ)) = 1+a*y/(n:ℝ) := by
  have hd := div_le_div_of_nonneg_right hy (Nat.cast_nonneg (α:=ℝ) n)
  simp only [roof,BP.low,Ref.T,if_true,min_eq_left hd]
  ring

def ratio (n : ℕ) (a y : ℝ) :=
  (1+a*y/(n:ℝ))^n / (1+a/(n:ℝ))^n

theorem actual (hn : 0 < n) (ha : 0 < a) :
    ∃ f : Space n → ℝ, Law 0 f ∧
      (∀ᵐ x ∂sampling f, (n:ℝ)*information f x ∈ Icc (0:ℝ) 1) ∧
      ∀ y ∈ Ioc (0:ℝ) 1,
        ratio n a y / Real.exp (1/(n:ℝ)) ≤
          (sampling f).real {x | (n:ℝ)*information f x ≤ y} ∧
        (sampling f).real {x | (n:ℝ)*information f x ≤ y} ≤
          ratio n a y * Real.exp (1/(n:ℝ)) := by
  obtain ⟨f,hf,_,hp,_,_⟩ := BL.realize hn (by simp : 0 < 1+(n:ℝ)*0) zero_lt_one
    (roof_arc hn ha)
  letI := hf.sampling_prob
  have hn' : 0 < (n:ℝ) := by positivity
  have hb : 0 < 1/(n:ℝ) := by positivity
  have ht (t) (ht : 0 < t) := (tilt_info hf t).trans (hp t ht)
  have hs : ∀ᵐ x ∂sampling f, information f x ≤ 1 / (n:ℝ) := by
    apply cutoff (info_meas hf)
    intro s he
    rw [ht s (hb.trans_le he), ht _ hb, roof_above he,roof_above (le_refl _)]
  refine ⟨f,hf,?_,?_⟩
  · filter_upwards [hs,info_nn hf] with x hx hx'
    exact ⟨mul_nonneg hn'.le hx',(le_div_iff₀' hn').mp hx⟩
  intro y hy
  have hc : {x | (n:ℝ)*information f x ≤ y} = {x | information f x ≤ y/(n:ℝ)} := by
    ext x
    exact (le_div_iff₀' hn').symm
  rw [hc]
  apply tilt_sandwich (info_meas hf) (info_nn hf) hs (div_le_div_of_nonneg_right hy.2 hn'.le)
  · have := hy.1
    unfold ratio
    positivity
  rw [ht _ (div_pos hy.1 hn'), ht _ hb, roof_below hy.2,roof_above (le_refl _)]
  have hnz : (1+a/(n:ℝ))^n ≠ 0 := by positivity
  rw [ratio, ← mul_div_assoc,div_mul_cancel₀ _ hnz]

end Planar.Z8B
