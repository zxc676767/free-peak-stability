import FPArm
import FLGauge

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FP
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}

theorem arm (hr : MT.Adm I R) :
    ∃ b u : ℝ, 0 ≤ b ∧ 0 ≤ u ∧ 0 ≤ cost R ∧ b+u=raw R 0 ∧
      b ≤ bias R + Real.exp 2 * cost R ∧ armDiff R b u ≤ cost R := by
  obtain ⟨α,β,A,h⟩ := mixture hr
  obtain ⟨ha,hb,hc,hm,hl⟩ := h.param
  refine ⟨_,_,ha,hb,hc,hm,hl,h.arm_le.trans ?_⟩
  rw [h.cost.2]
  exact integral_mono h.prod_int.abs.integral_prod_left h.cost.1 (fun u => penalty_le (h.nn u))

theorem log_lost (hc : 0 ≤ c) : V.Free.lost 1 0 c ≤ c^2/2 := by
  have he : (∫ y in Ioc (0:ℝ) c, y^1) = c^2/2 := by
    rw [← intervalIntegral.integral_of_le hc,integral_pow]
    norm_num
  rw [V.Free.lost,show BP.time (-0) c = c by simp [BP.time],V.Flat.small,← he]
  have hh : Continuous (fun y : ℝ => V.ref 1 0 y * y^0) := by
    simp only [V.ref,V.flat,V.high_zero,show ∀ y, T 0 y = y by simp [T]]
    fun_prop
  apply setIntegral_mono_on ((hh.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (((continuous_id'.pow 1).integrableOn_Icc).mono_set Ioc_subset_Icc_self) measurableSet_Ioc
  intro y hy
  simp only [V.ref,V.flat,V.high_zero,BL.linear_moment,Nat.factorial_one,Nat.cast_one,
    show T 0 y = y by simp [T],pow_one,pow_zero,div_one,mul_one]
  exact mul_le_of_le_one_left hy.1.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.1.le))

theorem compare {f g : Space 1 → ℝ} (hf : Law 0 f) (hg : Law 0 g)
    (hc : 0 ≤ c) (hp : BL.ProfileOf g (high 0 c)) :
    dist 0 f ≤ BL.tv f g + c^2/2 := by
  rcases hc.eq_or_lt with h|h
  · subst c
    rw [V.high_zero] at hp
    have hm := (BL.moments hg one_pos (by simp) hp).1
    rw [ref_avg (by simp : 0 < (1:ℝ)+(↑(1:ℕ):ℝ)*0)] at hm
    simpa using upper (f:=f) hg hm
  have hi : c ∈ BP.interval (-0) := by simpa [BP.interval] using h
  obtain ⟨k,hk⟩ := V.Free.exists_approx hg one_pos (by simp) hi hp
  exact (upper hk.law hk.mean).trans ((FL.triangle hf hg hk.law).trans
    (add_le_add_left (((hk.bounds one_pos (by simp) hi).2).trans (log_lost hc)) _))

end Planar.FP
