import OPCouple
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}


variable {P : Space n → Dual n} {r R : ℝ} {ν : Measure (Space n)}

theorem contact_norm (hC : PR.Solid C) (hr : 0<r)
    (hb : closedBall 0 r ⊆ C) (hp : Touch C x p) : ‖p‖≤2/r := by
  have h : KY.Near C C 0 := fun x hx => ⟨x,hx,(dist_self _).le⟩
  exact h.polar_norm hr le_rfl (half_pos hr).le hb
    (fun _ hy => (sup_mem hC hy p).trans_eq hp.support)

theorem reach_bound (hC : PR.Solid C) (h₀ : 0∈interior C)
    (hc : C ⊆ closedBall 0 R) (hr : 0<r) (hx : r ≤ ‖x‖) :
    reach C x ≤ R/r := by
  have ht := ray hC h₀ (norm_pos_iff.mp (hr.trans_le hx))
  have hu := mem_closedBall.mp (hc ht.2)
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg ht.1.le] at hu
  exact (le_div_iff₀ hr).mpr ((mul_le_mul_of_nonneg_left hx ht.1.le).trans hu)

theorem speed_int [IsFiniteMeasure ν] (h : Pair A B C) (hδ : 0<δ)
    (hm : AEMeasurable P ν) (hp : ∀ᵐ x ∂ν, Touch C x (P x)) :
    Integrable (speed A δ P) ν := by
  have hf : AEMeasurable (speed A δ P) ν :=
    (((sup_cont h.a.compact).measurable.comp_aemeasurable hm).sub aemeasurable_const).div_const _
  refine (integrable_const (1/δ)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [hp] with x hx
  have h₁ := sup_mem h.a (interior_subset h.a0) (P x)
  have h₂ := sup_mem h.b (interior_subset h.b0) (P x)
  have he := sup_midpoint h.a h.b h.c h.mid (P x)
  rw [hx.support] at he
  rw [map_zero] at h₁ h₂
  rw [Real.norm_eq_abs,speed,abs_div,abs_of_pos hδ]
  apply div_le_div_of_nonneg_right _ hδ.le
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,he]

theorem loss_int [IsFiniteMeasure ν] (h : Pair A B C)
    (hp : ∀ᵐ x ∂ν, Touch C x (P x)) : Integrable (loss A B C) ν := by
  have hm : Measurable (loss A B C) :=
    measurable_const.sub
      (((continuous_gauge h.a.convex (mem_interior_iff_mem_nhds.mp h.a0)).measurable.inv.add
         (continuous_gauge h.b.convex (mem_interior_iff_mem_nhds.mp h.b0)).measurable.inv).mul
         (continuous_gauge h.c.convex (mem_interior_iff_mem_nhds.mp h.c0)).measurable)
  refine (integrable_const (2:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hp] with x hx
  rw [Real.norm_of_nonneg (loss_pos h hx),loss]
  exact sub_le_self _ (mul_nonneg (add_nonneg (ray h.a h.a0 hx.nz).1.le
    (ray h.b h.b0 hx.nz).1.le) (gauge_nonneg _))

end Planar.OP
