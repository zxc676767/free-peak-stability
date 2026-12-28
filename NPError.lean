import NPIntegral
import NPEval
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.NP
open Dimension LV NJ
variable {n : ℕ} {A B C K G : Set (Space n)} {X Y : Space n → Space n}
  {w x y z : Space n} {ω : Dir n} {m D R δ M : ℝ} {p : Space n →L[ℝ] ℝ}


def deviation (A C : Set (Space n)) (w : Space n) (δ : ℝ)
    (H J : Shape n) (W : Edge n) (ω : Dir n) :=
  |change A C w δ (LD.normal H ω) - LD.normal J ω (W ω)|

theorem deviation_le (h : Transport A C X Y) (ht : Tight B C G Y) [Nontrivial (Space n)]
    (hmix : C=JS.mix A B (1/2)) (hR : 0<R) (hc : C ⊆ closedBall 0 R)
    (hM : 0<M) (hm : 0<m) (hz : z∈interior C)
    (hr : ∀ᵐ ω ∂σ n, 2*m ≤ radius C z ω)
    (hp : ∀ᵐ ω ∂σ n, ‖LD.normal (prof h.c hz) ω‖ ≤ M)
    (hδ : 0<δ) (he : volume.real C-1 ≤ D*δ^2) (w : Space n)
    (J : Shape n) (W : Edge n) (hi : Integrable (err J (prof h.c hz) W) (σ n)) :
    Integrable (deviation A C w δ (prof h.c hz) J W) (σ n) ∧
    (∫ ω, deviation A C w δ (prof h.c hz) J W ω ∂σ n) ≤
      (mulGap M R m*coeff n m*D)*δ +
        M * (∫ ω, ‖trace (scaled X w δ) C z ω-W ω‖ ∂σ n) +
        (∫ ω, err J (prof h.c hz) W ω ∂σ n) := by
  obtain ⟨hj,hb⟩ := miss_bound h ht hmix hR hc hM hm hz hr hp hδ he w
  let H := prof h.c hz
  let V := trace (scaled X w δ) C z
  let f := deviation A C w δ H J W
  let g := fun ω => miss A C z w δ X H ω + M * ‖V ω-W ω‖ + err J H W ω
  have hf : AEStronglyMeasurable f (σ n) := by
    have hw := (Lp.stronglyMeasurable W).measurable.aemeasurable (μ:=σ n)
    exact (continuous_abs.measurable.comp_aemeasurable
      (((change_cont h.a h.c w δ).measurable.comp_aemeasurable (norm_meas H)).sub
        (eval_meas (norm_meas J) hw))).aestronglyMeasurable
  have hv : Integrable V (σ n) := (trace_c (h.scaled_lip w δ).continuous h.c hz
    ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk : Integrable (fun ω => ‖V ω - W ω‖) (σ n) := (hv.sub ((Lp.memLp W).integrable (by norm_num))).norm
  have hg : Integrable g (σ n) := (hj.add (hk.const_mul _)).add hi
  have hu : ∀ᵐ ω ∂σ n, f ω ≤ g ω := by
    filter_upwards [hp] with ω hω
    let p := LD.normal H ω
    let a := change A C w δ p
    let b := LD.normal J ω (W ω)
    have h₁ := abs_sub_le a (p (V ω)) b
    have h₂ := abs_sub_le (p (V ω)) (p (W ω)) b
    have h₃ : |p (V ω)-p (W ω)| ≤ M*‖V ω-W ω‖ := by
      rw [← map_sub]
      exact (p.le_opNorm _).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))
    change |a-b| ≤ |a-p (V ω)| + M*‖V ω-W ω‖ + |p (W ω)-b|
    linarith only [h₁,h₂,h₃]
  have hi' : Integrable f (σ n) := by
    refine hg.mono' hf ?_
    filter_upwards [hu] with ω hω
    rwa [Real.norm_eq_abs,show |f ω| = f ω from abs_abs _]
  refine ⟨hi',(integral_mono_ae hi' hg hu).trans ?_⟩
  unfold g
  rw [integral_add (f:= fun ω => miss A C z w δ X H ω + M*‖V ω-W ω‖)
      (g:=err J H W) (hj.add (hk.const_mul M)) hi,
    integral_add (f:=miss A C z w δ X H) hj (hk.const_mul M),integral_const_mul]
  exact add_le_add (add_le_add hb le_rfl) le_rfl

end Planar.NP
