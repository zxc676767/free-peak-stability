import QCGap
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QC
open Dimension ND NP NJ OP OQ BL HG
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ}

theorem compare {R T V W : Dir n → ℝ} (hr : Integrable R (σ n)) (ht : Integrable T (σ n))
    (hv : Integrable V (σ n)) (hw : Integrable W (σ n)) :
    |(∫ ω, |R ω-T ω| ∂σ n)-(∫ ω, |V ω-W ω| ∂σ n)| ≤
      (∫ ω, |R ω-V ω| ∂σ n)+(∫ ω, |T ω-W ω| ∂σ n) := by
  rw [← integral_sub (show Integrable (fun ω => |R ω-T ω|) (σ n) from (hr.sub ht).abs)
      (show Integrable (fun ω => |V ω-W ω|) (σ n) from (hv.sub hw).abs),
    ← integral_add (show Integrable (fun ω => |R ω-V ω|) (σ n) from (hr.sub hv).abs)
      (show Integrable (fun ω => |T ω-W ω|) (σ n) from (ht.sub hw).abs),←Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((hr.sub hv).abs).add (ht.sub hw).abs) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  apply le_trans (abs_abs_sub_abs_le_abs_sub _ _)
  rw [show R ω-T ω-(V ω-W ω)=R ω-V ω-(T ω-W ω) by ring]
  exact abs_sub _ _

def cost (K : Set (Space n)) (F : Dir n → ℝ) (β : ℝ) (x : Space n) :=
  ∫ ω, power K ω*|F ω-(β+nu K 0 ω x)| ∂σ n

def diff (S H : ℕ → Set (Space n)) (d : ℕ → ℝ) (j : ℕ) (ω : Dir n) :=
  (power (S j) ω-power (H j) ω)/d j

theorem exact_diff {j : ℕ} (hn : 0<n) (hs : PR.Solid (S j)) (hs' : 0∈interior (S j))
    (hj : PR.Solid (J j)) (hj' : 0∈interior (J j)) (hd : 0<d j) (H : ℕ → Set (Space n)) :
    (∫ ω, |diff S H d j ω - diff J H d j ω| ∂σ n) = n*(delta (S j) (J j)/d j) := by
  simp only [diff,←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hd,integral_div]
  rw [gap hn hs hs' hj hj',←mul_div_assoc,mul_div_cancel₀ _ (by positivity : (n:ℝ)≠0)]

theorem exact_cost (hk : PR.Solid K) (hz : 0∈interior K) (F : Dir n → ℝ) (β : ℝ) (x : Space n) :
    (∫ ω, |(n:ℝ)*power K ω*F ω-(n:ℝ)*power K ω*(β+nu K 0 ω x)| ∂σ n) =
      n*cost K F β x := by
  rw [cost,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  have h : 0≤power K ω := pow_nonneg (ray hk hz (dir_nz ω)).1.le n
  rw [←mul_sub,abs_mul,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) h),mul_assoc]
end Planar.QC
