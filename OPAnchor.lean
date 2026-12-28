import OPPad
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

theorem square_bd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → Space n} {V : Ω → Space n}
    (ht : Tendsto (fun j => ∫ x, ‖F j x - V x‖^2 ∂μ) atTop (𝓝 0))
    (hm : ∀ᶠ j in atTop, MemLp (F j) 2 μ) (hm' : MemLp V 2 μ) :
    ∃ M>0, ∀ᶠ j in atTop, (∫ x, ‖F j x‖^2 ∂μ) ≤ M := by
  have hv := (memLp_two_iff_integrable_sq_norm hm'.1).mp hm'
  have hi := hm.mono fun _ hj => (memLp_two_iff_integrable_sq_norm hj.1).mp hj
  have hnn : 0≤∫ x, ‖V x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine ⟨2+2*(∫ x, ‖V x‖^2 ∂μ),by positivity,?_⟩
  filter_upwards [hi,hm,ht.eventually_lt_const zero_lt_one] with j hi' hj he
  have hu : Integrable (fun x => ‖F j x - V x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (hj.sub hm').1).mp (hj.sub hm')
  have hh : (∫ x, ‖F j x‖^2 ∂μ) ≤
      ∫ x, 2*‖F j x - V x‖^2+2*‖V x‖^2 ∂μ := by
    apply integral_mono hi' ((hu.const_mul 2).add (hv.const_mul 2))
    intro x
    simp only [Pi.add_apply]
    have hf := norm_add_le (F j x - V x) (V x)
    rw [sub_add_cancel] at hf
    exact (pow_le_pow_left₀ (norm_nonneg _) hf 2).trans
      (by linarith only [sq_nonneg (‖F j x - V x‖ - ‖V x‖)])
  rw [integral_add (hu.const_mul 2) (hv.const_mul 2),integral_const_mul,integral_const_mul] at hh
  linarith only [hh,he]

theorem anchor (h : Transport A C X Y) (ht : Tight B C G Y)
    (hr : 0<r) (hs : closedBall z r ⊆ C)
    (hδ : 0<δ) (hd : volume.real C-1 ≤ D*δ^2)
    (hM : (∫ x in closedBall z r, ‖scaled X w δ x‖^2) ≤ M)
    (he : (M+r^2*D)*δ^2 < volume.real (closedBall z r)*r^2) :
    ∃ x∈G, x∈closedBall z r ∧ ‖disp X w x‖ ≤ r := by
  let U := closedBall z r
  have h₁ := measureReal_inter_add_diff (μ:=volume) ht.meas
    (show volume U ≠ ∞ from (isCompact_closedBall _ _).measure_lt_top.ne)
  have h₂ : volume.real (U \ G) ≤ D*δ^2 := by
    refine (measureReal_mono (diff_subset_diff_left hs)
      (measure_ne_top_of_subset diff_subset h.c.compact.measure_lt_top.ne)).trans ?_
    have hm := ENNReal.toReal_mono (measure_ne_top_of_subset ht.sub h.c.compact.measure_lt_top.ne)
      ht.mass
    rw [measureReal_diff ht.sub ht.meas h.c.compact.measure_lt_top.ne]
    exact (sub_le_sub_left (show 1≤volume.real G by simpa) _).trans hd
  have hi : IntegrableOn (fun x => ‖scaled X w δ x‖^2) U :=
    ((h.scaled_lip w δ).continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hj : IntegrableOn (fun _ : Space n => r^2) (U ∩ G) :=
    integrableOn_const.mpr (Or.inr ((measure_mono inter_subset_left).trans_lt
      (show volume U < ∞ from (isCompact_closedBall _ _).measure_lt_top)))
  by_contra! hx
  have hh : (∫ _x in U ∩ G, r^2) ≤ ∫ x in U, δ^2*‖scaled X w δ x‖^2 := by
    refine le_trans ?_ (setIntegral_mono_set (s:=U ∩ G) (Integrable.const_mul hi (δ^2))
      (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Eventually.of_forall inter_subset_left))
    apply setIntegral_mono_on hj ((Integrable.const_mul hi (δ^2)).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)) (measurableSet_closedBall.inter ht.meas)
    intro x hx'
    rw [scaled,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hδ).le,
      ← mul_pow,mul_inv_cancel_left₀ hδ.ne']
    exact pow_le_pow_left₀ hr.le (hx x hx'.2 hx'.1).le _
  rw [setIntegral_const,smul_eq_mul,integral_const_mul] at hh
  change (∫ x in U, ‖scaled X w δ x‖^2) ≤ M at hM
  change (M+r^2*D)*δ^2 < volume.real U*r^2 at he
  linarith only [hh,he,congrArg (fun y : ℝ => y*r^2) h₁,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg r),mul_le_mul_of_nonneg_left hM (sq_nonneg δ)]

end Planar.OP
