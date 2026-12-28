import BBXEnergy
import BAQGlobal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBX
open Dimension BAV YH ICZ
variable {n : ℕ} {s c ε η β l L C h a : ℝ} {x : Space n}


variable {m : ℕ}

def multiplier (n : ℕ) (ε : ℝ) :=
  Real.sqrt ((n:ℝ)^2*ε^n/(2^(n+3)*(n.factorial:ℝ)))

def boundaryCoeff (n : ℕ) (s ε : ℝ) :=
  multiplier n ε * IDE.score n s 0 1 1

def interiorCoeff (n : ℕ) (s ε : ℝ) :=
  multiplier n ε * IDE.score n s 0 2 0

theorem reduced (m : ℕ) (hε : ε∈Ioo (0:ℝ) 1) (he : ε<η) :
    multiplier (m+2) ε = weight m ε η := by
  rw [multiplier,←weight_sq m hε he,Real.sqrt_sq (weight_pos m hε he).le]

theorem scores (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    0<IDE.score n s 0 2 0 ∧ IDE.score n s 0 2 0<IDE.score n s 0 1 1 := by
  refine ⟨?_,IDE.gap hn hs le_rfl (by norm_num) le_rfl zero_le_one zero_le_one
    (by norm_num) zero_lt_one⟩
  have hc : (0:ℝ)∈Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero,zero_lt_one⟩
  refine lt_of_lt_of_le ?_ (IDE.le_score hn hs le_rfl (by norm_num) le_rfl hc)
  rw [IDE.payoff,zero_mul,zero_mul,neg_zero,zero_add,add_zero]
  exact mul_pos two_pos (price_pos (by omega) hs hc)

theorem coeffs (hs : 0<1+((m+2:ℕ):ℝ)*s) (hε : ε∈Ioo (0:ℝ) 1) (he : ε<η) :
    marked (m+2) s ε η/(2*volume.real (cut (m+2) ε)*Real.sqrt (energy m ε η)) =
      boundaryCoeff (m+2) s ε ∧
    unmarked (m+2) s ε η/(2*volume.real (cut (m+2) ε)*Real.sqrt (energy m ε η)) =
      interiorCoeff (m+2) s ε ∧
    0 < interiorCoeff (m+2) s ε ∧ interiorCoeff (m+2) s ε<boundaryCoeff (m+2) s ε := by
  have hn : 1<m+2 := by omega
  rw [boundaryCoeff,interiorCoeff,reduced m hε he,
    (scales hn hs hε.1 he).1,(scales hn hs hε.1 he).2]
  have hw := weight_pos m hε he
  exact ⟨by rw [weight];ring,by rw [weight];ring,mul_pos hw (scores hn hs).1,
    mul_lt_mul_of_pos_left (scores hn hs).2 hw⟩

/-- Strictly increasing while the explicit minimizer remains valid. -/
theorem increasing (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    StrictMonoOn (boundaryCoeff n s) (Ioi 0) := by
  intro ε hε η _ he
  have h₀ : 0<ε := hε
  have hn' : 0<n := by omega
  refine mul_lt_mul_of_pos_right ?_ ((scores hn hs).1.trans (scores hn hs).2)
  unfold multiplier
  exact Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ he h₀.le hn'.ne') (by positivity))
      (by positivity))

theorem vanish (hn : 1<n) (s : ℝ) :
    Tendsto (boundaryCoeff n s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : Continuous (boundaryCoeff n s) := by
    unfold boundaryCoeff multiplier
    fun_prop
  simpa only [boundaryCoeff,multiplier,zero_pow (by omega : n≠0),mul_zero,zero_div,
    Real.sqrt_zero,zero_mul] using (hc.continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

/-- Small cuts exhibit a strict contact gap, yet their optimized marked
coefficient stays below the unrestricted global lower limit. -/
theorem below_global (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), boundaryCoeff (m+2) s ε < IGH.lower m s :=
  (vanish (show 1<m+2 by omega) s).eventually_lt_const (BAQ.range hs).1


theorem exact_normalized (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η, ε<η →
    let D := 2*volume.real (cut (m+2) ε)*Real.sqrt (energy m ε η)
    sInf (levels (m+2) (bill s ε η))/D = boundaryCoeff (m+2) s ε ∧
    sInf (levels (m+2) (plain s ε η))/D = interiorCoeff (m+2) s ε ∧
    0 < interiorCoeff (m+2) s ε ∧ interiorCoeff (m+2) s ε < boundaryCoeff (m+2) s ε ∧
    boundaryCoeff (m+2) s ε < IGH.lower m s := by
  have hn : 1<m+2 := by omega
  filter_upwards [minima hn hs,below_global hs,small hn zero_lt_one 1] with ε H h₁ h₂
  intro η he D
  obtain ⟨hM,hU,_⟩ := H η he
  rw [hM.1.csInf_eq,hU.1.csInf_eq]
  obtain ⟨a,b,c,d⟩ := coeffs hs h₂.1 he
  exact ⟨a,b,c,d,h₁⟩

end Planar.BBX
