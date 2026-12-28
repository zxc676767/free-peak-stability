import OPNormalL2
import OPResidualL2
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

open JS LV
variable {w : Space n}

variable {X : Space n → Space n} {G : Set (Space n)} {M : ℝ}



theorem square_three (a b c d : ℝ) :
    |a-d|^2 ≤ 3*(|a-b|^2+(b-c)^2+(c-d)^2) := by
  rw [sq_abs,sq_abs]
  linarith only [sq_nonneg ((a-b)-(b-c)),sq_nonneg ((a-b)-(c-d)),sq_nonneg ((b-c)-(c-d))]

theorem support_square (h : Transport A C X Y) (W : Edge n) (hz : z∈interior C)
    (_hM : 0<M) (hp : ∀ᵐ ω ∂σ n, ‖nu C z ω‖≤M)
    (hi : Integrable (fun ω => (residue A C z w δ X ω)^2) (σ n))
    (hj : MemLp (component C z W) 2 (σ n)) (hk : MemLp (component K z W) 2 (σ n)) :
    (∫ ω, (supportError A C K w z δ W ω)^2 ∂σ n) ≤
    3*((∫ ω, (residue A C z w δ X ω)^2 ∂σ n)+
      M^2*(∫ ω, ‖trace (scaled X w δ) C z ω-W ω‖^2 ∂σ n)+
      (∫ ω, (component C z W ω-component K z W ω)^2 ∂σ n)) := by
  let T := trace (scaled X w δ) C z
  have hv := ((trace_c (h.scaled_lip w δ).continuous h.c hz).memLp_of_hasCompactSupport
    (p:=(2:ℝ≥0∞)) (μ:=σ n) (HasCompactSupport.of_compactSpace _)).sub (Lp.memLp W)
  have ht : Integrable (fun ω => ‖T ω-W ω‖^2) (σ n) :=
    (memLp_two_iff_integrable_sq_norm hv.1).mp hv
  have hw : Integrable (fun ω => (component C z W ω-component K z W ω)^2) (σ n) := by
    have hu := hj.sub hk
    simpa only [Pi.sub_apply,Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm hu.1).mp hu
  let H := fun ω => 3*((residue A C z w δ X ω)^2+M^2*‖T ω-W ω‖^2+
    (component C z W ω-component K z W ω)^2)
  have hh : Integrable H (σ n) := ((hi.add (ht.const_mul _)).add hw).const_mul _
  have hu : ∀ᵐ ω ∂σ n, (supportError A C K w z δ W ω)^2≤H ω := by
    filter_upwards [hp] with ω hω
    have hp' : (nu C z ω (T ω)-nu C z ω (W ω))^2 ≤ M^2*‖T ω-W ω‖^2 := by
      rw [←map_sub,←sq_abs,←mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (((nu C z ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))) 2
    exact (square_three _ (nu C z ω (T ω)) (nu C z ω (W ω)) _).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_left hp' _) _) (by norm_num))
  have he : Integrable (fun ω => (supportError A C K w z δ W ω)^2) (σ n) := by
    refine hh.mono' ?_ ?_
    · have hu' := (change_cont h.a h.c w δ).measurable.comp_aemeasurable (OQ.nu_meas C z)
      exact (hu'.aestronglyMeasurable.sub hk.1).norm.pow 2
    filter_upwards [hu] with ω hω
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (integral_mono_ae he hh hu).trans_eq ?_
  have hu' : Integrable (fun ω => (residue A C z w δ X ω)^2+M^2*‖T ω-W ω‖^2)
      (σ n) := hi.add (ht.const_mul _)
  unfold H
  rw [integral_const_mul,integral_add hu' hw,
    integral_add hi (ht.const_mul _),integral_const_mul]

end Planar.OP
