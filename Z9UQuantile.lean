import JASample
import Z9RPair
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.Z9U
open ND Dimension Z9R ProbabilityTheory
set_option maxHeartbeats 1100000
variable {n : ℕ} {f : Space n → ℝ} {x y a b c d t u v z : ℝ} {R : ℝ → ℝ}


variable {P Q : Measure ℝ}

def NoCross (P Q : Measure ℝ) : Prop :=
  ∀ {a b d : ℝ}, 0 < a → 0 < a+d → a < b →
    cdf Q (a+d) < cdf P a → cdf P b < cdf Q (b+d) → False

theorem q_le (hu : u ∈ Ioo (0:ℝ) 1) (P : Measure ℝ) :
    u ≤ cdf P (JA.quantile P u) := (JA.quantile_le hu _).mp le_rfl

theorem q_mono (P : Measure ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (huv : u ≤ v) : JA.quantile P u ≤ JA.quantile P v :=
  (JA.quantile_le hu _).mpr (huv.trans (q_le hv P))

theorem orig_quantile_nn (hf : Law 0 f) (hu : u ∈ Ioo (0:ℝ) 1) :
    0 ≤ JA.quantile (original f) u := by
  letI := orig_prob hf
  by_contra! h
  have he := measure_mono_null (Iic_subset_Iio.mpr h) (orig_neg hf)
  have h₁ := q_le hu (original f)
  rw [cdf_eq_real,Measure.real,he,ENNReal.toReal_zero] at h₁
  exact hu.1.not_le h₁

theorem NoCross.quantile (h : NoCross P Q)
    (hP : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ JA.quantile P u) (hQ : cdf Q 0 = 0) :
    MonotoneOn (fun t => JA.quantile Q t - JA.quantile P t) (Ioo (0:ℝ) 1) := by
  intro u hu v hv huv
  by_contra! he
  obtain ⟨d,hd,hd'⟩ := exists_between he
  have hq : 0 < JA.quantile Q u := by
    by_contra! hq
    exact hu.1.not_le (((JA.quantile_le hu _).mp hq).trans_eq hQ)
  obtain ⟨a,ha,ha'⟩ := exists_between (show
    max (JA.quantile P u) (-d) < JA.quantile Q u-d from
      max_lt (by linarith) (by linarith))
  obtain ⟨b,hb,hb'⟩ := exists_between (show JA.quantile Q v-d < JA.quantile P v by linarith)
  have ha₁ := (max_lt_iff.mp ha).1
  have ha₂ := (max_lt_iff.mp ha).2
  refine h (d:=d) ((hP u hu).trans_lt ha₁) (by linarith) (ha'.trans
    ((sub_le_sub_right (q_mono Q hu hv huv) d).trans_lt hb)) ?_ ?_
  · apply lt_of_lt_of_le _ ((JA.quantile_le hu _).mp ha₁.le)
    exact lt_of_not_ge (fun hx => (show a+d < JA.quantile Q u by linarith).not_le
      ((JA.quantile_le hu _).mpr hx))
  apply lt_of_lt_of_le _ ((JA.quantile_le hv _).mp (show JA.quantile Q v ≤ b+d by linarith))
  exact lt_of_not_ge (fun hx => hb'.not_le ((JA.quantile_le hv _).mpr hx))

end Planar.Z9U
