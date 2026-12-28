import YJDual
import YJCompact
import YRMass
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YJ
open Dimension ND NP NJ OP OQ BL HG QC YH
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {s b c : ℝ} {x : Space n}

def residual (K : Set (Space n)) (F : Dir n → ℝ) (b : ℝ) (x : Space n) (ω : Dir n) :=
  power K ω*(F ω-(b+nu K 0 ω x))

def posMass (K : Set (Space n)) (F : Dir n → ℝ) (b : ℝ) (x : Space n) :=
  plus (σ n) (residual K F b x)
def negMass (K : Set (Space n)) (F : Dir n → ℝ) (b : ℝ) (x : Space n) :=
  minus (σ n) (residual K F b x)

theorem residual_int (h : Motion K S H d F) (b : ℝ) (x : Space n) :
    Integrable (residual K F b x) (σ n) := by
  refine ((rate_int h.body h.interior h.square).sub (move_int h.body h.interior b x)).congr ?_
  filter_upwards with ω
  simp only [Pi.sub_apply,residual,mul_sub]

theorem sum_mass (h : Motion K S H d F) (b : ℝ) (x : Space n) :
    posMass K F b x + negMass K F b x = QC.cost K F b x := by
  refine (parts (residual_int h b x)).1.trans ?_
  apply integral_congr_ae
  filter_upwards with ω
  rw [residual,abs_mul,abs_of_pos (show 0<power K ω from
    pow_pos (ray h.body h.interior (dir_nz ω)).1 _)]

theorem diff_mass (h : Motion K S H d F) (b : ℝ) (x : Space n) :
    posMass K F b x - negMass K F b x =
      (∫ ω, power K ω*F ω ∂σ n) - volume.real K*n*b := by
  refine (parts (residual_int h b x)).2.trans ?_
  rw [←YR.affine_mass h.pos h.body h.interior b x,
    ←integral_sub (rate_int h.body h.interior h.square) (move_int h.body h.interior b x)]
  simp only [residual,mul_sub]

theorem masses (h : Motion K S H d F) (b : ℝ) (x : Space n) :
    posMass K F b x =
      (QC.cost K F b x + ((∫ ω, power K ω*F ω ∂σ n) - volume.real K*n*b))/2 ∧
    negMass K F b x =
      (QC.cost K F b x - ((∫ ω, power K ω*F ω ∂σ n) - volume.real K*n*b))/2 := by
  rw [←sum_mass h,←diff_mass h b x]
  constructor <;> ring

def fitScore (s : ℝ) (K : Set (Space n)) (F : Dir n → ℝ) (b : ℝ) (x : Space n) :=
  score n s (posMass K F b x) (negMass K F b x)
def joint (s : ℝ) (K : Set (Space n)) (F : Dir n → ℝ) :=
  sInf {v | ∃ b x, v=fitScore s K F b x}

theorem fit_lower (h : Motion K S H d F) (hs : 0<1+(n:ℝ)*s) (b : ℝ) (x : Space n) :
    QC.cost K F b x * price n s 0 ≤ fitScore s K F b x := by
  rw [←sum_mass h]
  exact baseline h.pos hs (plus_nn _ _) (minus_nn _ _)

end Planar.YJ
