import NPBand
import NPNorm
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.NP
open Dimension LV NJ
variable {n : ℕ} {A B C K G : Set (Space n)} {X Y : Space n → Space n}
  {w x y z : Space n} {ω : Dir n} {m D R δ M : ℝ} {p : Space n →L[ℝ] ℝ}


abbrev Shape (n : ℕ) := LD.Profile (volume : Measure (Space n))

def change (A C : Set (Space n)) (w : Space n) (δ : ℝ) (p : Dual n) :=
  (supVal A p - p w - supVal C p)/δ

def miss (A C : Set (Space n)) (z w : Space n) (δ : ℝ) (X : Space n → Space n)
    (H : Shape n) (ω : Dir n) :=
  |change A C w δ (LD.normal H ω) - LD.normal H ω (trace (scaled X w δ) C z ω)|

theorem change_cont (ha : PR.Solid A) (hc : PR.Solid C) (w : Space n) (δ : ℝ) :
    Continuous (change A C w δ) :=
  (((sup_cont ha.compact).sub (ContinuousLinearMap.apply ℝ ℝ w).continuous).sub
    (sup_cont hc.compact)).div_const _

theorem miss_eq (h : Transport A C X Y)
    (hs : ∀ u∈C, p u ≤ p x) (hx : x ∈ C) (hδ : 0<δ) (w : Space n) :
    |change A C w δ p - p (scaled X w δ x)| =
      δ⁻¹ * (supVal A p - p (X x)) := by
  obtain ⟨v,hv,hv',_⟩ := sup_bound h.c p
  have he : supVal C p = p x :=
    le_antisymm (hv'.le.trans (hs v hv)) (sup_mem h.c hx p)
  have hh := sub_nonneg.mpr (sup_mem h.a (h.mem x) p)
  rw [change,scaled,disp,map_smul,map_sub,map_sub,smul_eq_mul,he]
  rw [show (supVal A p - p w - p x)/δ - δ⁻¹ * (p (X x)-p x-p w) =
      δ⁻¹ * (supVal A p - p (X x)) by rw [div_eq_mul_inv];ring,
    abs_of_nonneg (mul_nonneg (inv_pos.mpr hδ).le hh)]

theorem miss_bound [Nontrivial (Space n)] (h : Transport A C X Y) (ht : Tight B C G Y)
    (hmix : C=JS.mix A B (1/2)) (hR : 0<R) (hc : C ⊆ closedBall 0 R)
    (hM : 0<M) (hm : 0<m) (hz : z∈interior C)
    (hr : ∀ᵐ ω ∂σ n, 2*m ≤ radius C z ω)
    (hp : ∀ᵐ ω ∂σ n, ‖LD.normal (prof h.c hz) ω‖ ≤ M)
    (hδ : 0<δ) (he : volume.real C-1 ≤ D*δ^2) (w : Space n) :
    Integrable (miss A C z w δ X (prof h.c hz)) (σ n) ∧
    (∫ ω, miss A C z w δ X (prof h.c hz) ω ∂σ n) ≤
      (mulGap M R m*coeff n m*D)*δ := by
  obtain ⟨hi,hb⟩ := ht.bad_int h.c
  obtain ⟨hj,hu,hk⟩ := polar z hi
  let H := prof h.c hz
  let f := miss A C z w δ X H
  let T := mulGap M R m
  let g := fun ω => δ⁻¹ * (T * (coeff n m * rad z (bad C G) ω))
  have hm' : AEStronglyMeasurable f (σ n) := by
    have hp' := norm_meas H
    have hv := (trace_c (h.scaled_lip w δ).continuous h.c hz).measurable
    exact (continuous_abs.measurable.comp_aemeasurable
      (((change_cont h.a h.c w δ).measurable.comp_aemeasurable hp').sub
        (eval_meas hp' hv.aemeasurable))).aestronglyMeasurable
  have hg : Integrable g (σ n) := ((hj.const_mul _).const_mul _).const_mul _
  have hw : ∀ᵐ ω ∂σ n, f ω ≤ g ω := by
    filter_upwards [hr,hp,hk,LD.normal_ae H] with ω hr' hp' hk' hω
    have hs := contact_max h.c hz hω.1
    have hx := ray_mem h.c hz ω (radius C z ω) ⟨radius_pos h.c hz _,le_rfl⟩
    refine (miss_eq h hs hx hδ w).le.trans ?_
    exact mul_le_mul_of_nonneg_left (gap_ray h ht hmix hR hc hM hp' hm hz hr' hs hk')
      (inv_pos.mpr hδ).le
  have hf : Integrable f (σ n) := by
    refine hg.mono' hm' ?_
    filter_upwards [hw] with ω hω
    rwa [Real.norm_eq_abs,show |f ω| = f ω from abs_abs _]
  refine ⟨hf,(integral_mono_ae hf hg hw).trans ?_⟩
  unfold g
  rw [integral_const_mul,integral_const_mul,integral_const_mul,hu]
  have ht' := coef_pos hM hR hm
  have hc' := coeff_pos n hm
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hb.trans he) hc'.le) ht'.le) (inv_pos.mpr hδ).le).trans_eq ?_
  field_simp
  ring

end Planar.NP
