import NJSmooth
import NJPoint
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

variable {U : ℕ → Set (Space n)} {H : ℕ → Space n → Space n}
   {V : Velocity n} {P : ℕ → ℝ≥0}

theorem tri_sq (a b c d : Space n) : ‖a-d‖^2 ≤
    3*(‖b-a‖^2+‖b-c‖^2+‖c-d‖^2) := by
  have h : ‖a-d‖ ≤ ‖b-a‖ + ‖b-c‖ + ‖c-d‖ := by
    rw [norm_sub_rev b a]
    exact (norm_sub_le_norm_sub_add_norm_sub a c d).trans
      (add_le_add (norm_sub_le_norm_sub_add_norm_sub a b c) le_rfl)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
    sq_nonneg (‖b-a‖-‖b-c‖),sq_nonneg (‖b-c‖-‖c-d‖),sq_nonneg (‖c-d‖-‖b-a‖)]

theorem ball_sub (hx : x∈S) : closedBall x r ⊆ cthickening r S :=
  fun y hy => mem_cthickening_of_dist_le y x r S hx (mem_closedBall.mp hy)

theorem Family.window_cauchy (h : Family K U H V P D) (hr : 0<r) (hs : IsCompact S)
    (hn : S.Nonempty) (hi : cthickening r S ⊆ interior K) :
    Tendsto (fun q : ℕ × ℕ =>
      ∫ x in S, ‖window r (H q.1) x-window r (H q.2) x‖^2) atTop (𝓝 0) := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨R,hR⟩ := hs.exists_bound_of_continuousOn
    (continuous_id'.sub (continuous_const (y:=z))).continuousOn
  let M := mass n r * (R^2 * D)
  have hu (j) (hj : cthickening r S ⊆ U j) (x : Space n) (hx : x∈S) :
      ‖window r (H j) z-window r (H j) x‖^2 ≤ M := by
    rw [norm_sub_rev]
    exact (window_shift hr (h.lip j) (h.solid j).compact (h.solid j).convex
      ((ball_sub hz).trans hj) ((ball_sub hx).trans hj)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hR _ hx) _)
        (h.bd j) (integral_nonneg (energy_nonneg _)) (sq_nonneg _)) (mass_pos n hr).le)

  have hw := h.capture hs.cthickening hi
  have hp := h.window_point ((ball_sub hz).trans hi)
  letI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  rw [← integral_zero (μ:=volume.restrict S) (G:=ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 3*(M+1+M))
    (Eventually.of_forall fun q =>
      (((window_c _ (h.lip q.1)).sub (window_c _ (h.lip q.2))).norm.pow 2).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [top1.eventually hw,top2.eventually hw,hp.eventually
      (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with q hq hq' hq''
    filter_upwards [ae_restrict_mem (μ:=volume) hs.measurableSet] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (tri_sq _ (window r (H q.1) z) (window r (H q.2) z) _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hu _ hq _ hx) (le_of_lt hq''))
        (hu _ hq' _ hx)) (by norm_num))
  filter_upwards [ae_restrict_mem (μ:=volume) hs.measurableSet] with x hx
  exact h.window_point ((ball_sub hx).trans hi)

theorem Family.mean_cauchy (h : Family K U H V P D) (hr : 0<r) (hs : IsCompact S)
    (hn : S.Nonempty) (hi : cthickening r S ⊆ interior K) :
    Tendsto (fun q : ℕ × ℕ =>
      ∫ x in S, ‖mean r (H q.1) x-mean r (H q.2) x‖^2) atTop (𝓝 0) := by
  simpa only [mean,← smul_sub,norm_smul,mul_pow,integral_const_mul,mul_zero]
    using (h.window_cauchy hr hs hn hi).const_mul (‖(mass n r)⁻¹‖^2)

end Planar.NJ

