import OPFinal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}
open NJ
local notation "Ipos" => Ioi (0:ℝ)
variable {ω : Dir n}


def penalty : ℕ → ℝ
  | 0 => 0
  | k+1 => k+2*penalty k

theorem penalty_nn (k : ℕ) : 0 ≤ penalty k := by
  induction k with
  | zero => exact le_rfl
  | succ k h => rw [penalty];positivity

theorem power_taylor {u : ℝ} (hu : |u|≤1) (k : ℕ) :
    (1+u)^k ≤ 1+k*u+penalty k*u^2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  induction k with
  | zero => simp [penalty]
  | succ k h =>
    rw [pow_succ,penalty,Nat.cast_add,Nat.cast_one]
    refine (mul_le_mul_of_nonneg_right h (show 0≤1+u by linarith)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hr
      (mul_nonneg (penalty_nn k) (sq_nonneg u))]

theorem power_lower {u v : ℝ} (hr : 0<r) (hu : r≤u) (hv : u≤v)
    (hn : 0<n) : r^(n-1)*(v-u) ≤ v^n-u^n := by
  have hh := pow_le_pow_left₀ hr.le (hu.trans hv) (n-1)
  have h := pow_le_pow_left₀ (hr.le.trans hu) hv (n-1)
  have hp := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hv)
  have hq := mul_le_mul_of_nonneg_right h (hr.le.trans hu)
  rw [mul_sub (v^(n-1)),← pow_succ,Nat.sub_add_cancel hn] at hp
  rw [← pow_succ,Nat.sub_add_cancel hn] at hq
  linarith only [hp,hq]

theorem power_bound {a b c u l : ℝ} (hn : 0<n)
    (hr : 0<r) (ha : r≤a) (hb : r≤b) (hc : r≤c) (hc' : c≤R)
    (hu : |u| ≤ 1) (ha' : a≤c*(1+u)) (hb' : b≤c*(1-u))
    (hl : 0≤l) (he : l*c=2*c-a-b) :
    r^n*l ≤ 2*c^n-a^n-b^n + R^n*(2*penalty n)*u^2 := by
  have ha₁ := power_lower hr ha ha' hn
  have hb₁ := power_lower hr hb hb' hn
  rw [mul_pow] at ha₁ hb₁
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr.le.trans hc) hc' n)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (penalty_nn n)) (sq_nonneg u))
  have hc₁ := pow_nonneg (hr.le.trans hc) n
  have ha₂ := mul_le_mul_of_nonneg_left (power_taylor hu n) hc₁
  have hb₂ := mul_le_mul_of_nonneg_left (power_taylor (u:=-u)
    (by rwa [abs_neg]) n) hc₁
  rw [← sub_eq_add_neg] at hb₂
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hl)
    (pow_nonneg hr.le (n-1))
  rw [he,mul_comm l r,← mul_assoc,← pow_succ,Nat.sub_add_cancel hn] at ht
  linarith only [ha₁,hb₁,ha₂,hb₂,hh,ht]

theorem sphere_lower (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hr : 0<r) (hb : closedBall 0 r ⊆ K) (ω : Dir n) : r≤reach K ω.1 := by
  have hx : r • ω.1 ∈ K := hb (by rw [mem_closedBall_zero_iff,norm_smul,
    Real.norm_of_nonneg hr.le,norm_eq_of_mem_sphere,mul_one])
  have hh := (gauge_le_one_iff_mem_closure hk.convex
    (mem_interior_iff_mem_nhds.mp h₀)).mpr (subset_closure hx)
  rw [gauge_smul_of_nonneg hr.le,smul_eq_mul] at hh
  rw [reach,← one_div]
  exact (le_div_iff₀ (gauge_good hk h₀ (dir_nz ω))).mpr hh

end Planar.OP
