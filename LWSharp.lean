import LWExact

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LW
open Dimension ND BL HG

variable {n : ℕ} {r x y d a b t C D : ℝ}
  {A B : Set (Space n)} {w : Space n}

theorem delta_exact (n : ℕ) (hb : 0<b) (hb' : b≤1) :
    delta (shell (box2 n 1 1) 0 1) (box2 n b⁻¹ b) = 2*(1-b) := by
  apply le_antisymm _ (delta_lb n hb _)
  rw [show shell (box2 n 1 1) 0 1=box2 n 1 1 by simp [shell]]
  have hu := (box_solid n one_pos one_pos).compact
  have hv := (box_solid n (inv_pos.mpr hb) hb).compact
  have h₁ := measureReal_inter_add_diff hv.measurableSet (μ:=volume) hu.measure_lt_top.ne
  have h₂ := measureReal_inter_add_diff hu.measurableSet (μ:=volume) hv.measure_lt_top.ne
  rw [box_vol n one_pos one_pos,mul_one] at h₁
  rw [inter_comm,box_vol n (inv_pos.mpr hb) hb,inv_mul_cancel₀ hb.ne'] at h₂
  have hsub : box2 n 1 b ⊆ box2 n 1 1 ∩ box2 n b⁻¹ b := by
    intro p hp
    constructor
    · intro i
      refine Icc_subset_Icc le_rfl ?_ (hp i)
      cases i using Fin.cases
      · simp [edges]
      next i => cases i using Fin.cases <;> simp [edges,hb']
    intro i
    refine Icc_subset_Icc le_rfl ?_ (hp i)
    cases i using Fin.cases
    · simp only [edges,Fin.cons_zero]
      exact (one_le_inv₀ hb).mpr hb'
    next i => simp [edges]
  have hh := measureReal_mono (μ:=volume) hsub (hu.inter_right hv.isClosed).measure_lt_top.ne
  rw [box_vol n one_pos hb,one_mul] at hh
  rw [delta]
  linarith only [h₁,h₂,hh]

/-- A two-parameter sharpness family. The best symmetric difference is
exactly 2d and the exact deficit is t(1-t)d²/(1-d) for every weight.
One can thus vary either the distance or the weight independently. -/
theorem sharp (hn : 2≤n) (hd : 0<d) (hd' : d≤1/2) :
    ∃ A B : Set (Space n), PR.Solid A ∧ PR.Solid B ∧
      volume.real A=1 ∧ volume.real B=1 ∧
      IsLeast (Set.range fun w => delta (shell A w 1) B) (2*d) ∧
      ∀ t∈Icc (0:ℝ) 1, volume.real (JS.mix A B t)-1=t*(1-t)*d^2/(1-d) ∧
        volume.real (JS.mix A B t)-1 ≤ 2*min t (1-t)*d^2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hb : 0<1-d := by linarith
  refine ⟨_,_,box_solid m one_pos one_pos,box_solid m (inv_pos.mpr hb) hb,
    by rw [box_vol m one_pos one_pos,one_mul],
    by rw [box_vol m (inv_pos.mpr hb) hb,inv_mul_cancel₀ hb.ne'],?_,?_⟩
  · refine ⟨⟨0,by simpa only [sub_sub_cancel] using delta_exact m hb (by linarith)⟩,?_⟩
    rintro _ ⟨w,rfl⟩
    simpa only [sub_sub_cancel] using delta_lb m hb w
  intro t ht
  rw [mix_exact m hb ht,sub_sub_cancel]
  refine ⟨rfl,?_⟩
  have ht' := sub_nonneg.mpr ht.2
  have hm : t*(1-t) ≤ min t (1-t) := le_min
    (mul_le_of_le_one_right ht.1 (sub_le_self _ ht.1))
    (mul_le_of_le_one_left ht' ht.2)
  have hnn := mul_nonneg (le_min ht.1 ht') (sq_nonneg d)
  rw [div_le_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg d),mul_le_mul_of_nonneg_left hd' hnn]

end Planar.LW
