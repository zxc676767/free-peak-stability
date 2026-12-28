import LVTaylor

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}

open LJ
variable {S : Base n} {K : ℝ≥0} {F : Space n → Space n}
  {u w : Space n} {R D P : ℝ}

variable {φ : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}
    {L : ℝ≥0} {M : ℝ}


theorem half_diameter (hb : PR.Solid B) (hc : JS.mix A B (1/2) ⊆ closedBall 0 R)
    {x y : Space n} (hx : x∈A) (hy : y∈A) : ‖x-y‖ ≤ 4*R := by
  obtain ⟨z,hz⟩ := hb.nonempty
  let f (x : Space n) := (1/2:ℝ) • x + (1-1/2:ℝ) • z
  have hf (x : Space n) (hx : x∈A) : ‖f x‖ ≤ R := by
    rw [← dist_zero_right]
    exact mem_closedBall.mp (hc (Set.add_mem_add (Set.smul_mem_smul_set hx)
      (Set.smul_mem_smul_set hz)))
  have hs := (norm_sub_le _ _).trans (add_le_add (hf x hx) (hf y hy))
  rw [show f x-f y = (1/2:ℝ) • (x-y) by unfold f;rw [smul_sub];abel,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hs
  linarith only [hs]

theorem Transport.translated (h : Transport A C X Y) (hb : PR.Solid B)
    (hm : C = JS.mix A B (1/2)) (hv : 1 ≤ volume.real C) (hv' : volume.real C ≤ 2)
    (hR : 0<R) (hc : C ⊆ closedBall 0 R)
    (hw : (∫ x in C, ‖disp X w x‖) ≤ (2*R*2^n)*(2*Real.sqrt (volume.real C-1))) :
    ∀ p∈A, p-w ∈ closedBall 0 (5*R+2*(2*R*2^n)) := by
  intro p hp
  rw [mem_closedBall,dist_zero_right]
  have hc' : JS.mix A B (1/2) ⊆ closedBall 0 R := hm ▸ hc
  have ht (x : Space n) (hx : x∈C) : ‖p-w‖-5*R ≤ ‖disp X w x‖ := by
    have hu := add_le_add (half_diameter hb hc' hp (h.mem x))
      (show ‖x‖ ≤ R by rw [← dist_zero_right];exact mem_closedBall.mp (hc hx))
    have hr := (norm_add_le (p-X x+x) (disp X w x)).trans
      (add_le_add_right ((norm_add_le _ _).trans hu) _)
    rw [show p-X x+x+disp X w x = p-w by unfold disp;abel] at hr
    linarith only [hr]
  by_cases hp' : ‖p-w‖ ≤ 5*R
  · exact hp'.trans (le_add_of_nonneg_right (by positivity))
  have hi : IntegrableOn (fun _ : Space n => ‖p-w‖-5*R) C :=
    integrableOn_const.mpr (Or.inr h.c.compact.measure_lt_top)
  have hj := (h.lip w).continuous.norm.continuousOn.integrableOn_compact
    (μ:=volume) h.c.compact
  have hk := (setIntegral_mono_on hi hj h.c.compact.measurableSet ht).trans hw
  rw [setIntegral_const,smul_eq_mul] at hk
  have hs : Real.sqrt (volume.real C-1) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hv']⟩
  linarith only [hk,mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (le_of_not_ge hp')),
    mul_le_mul_of_nonneg_left hs (by positivity : 0≤2*R*2^n)]

end Planar.LV

