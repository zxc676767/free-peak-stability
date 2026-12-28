import OKFold


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

theorem move_interval {ρ P H X : ℝ} (hr : ρ∈Icc (0:ℝ) 1) (hp : 0≤P) :
    ∃ c : ℝ, ∀ y : ℝ,
    (X∈Icc (0:ℝ) 1 ∧ y∈Icc 0 H) ∧ P*y ≤ X ↔
    (X∈Icc (0:ℝ) 1 ∧ y+c∈Icc 0 H) ∧ ρ*(P*H-X)≤P*(y+c) ∧ P*(y+c)≤X+ρ*(P*H-X) := by
  by_cases hx : X∈Icc (0:ℝ) 1
  · simp only [hx,true_and,mem_Icc]
    rcases le_or_gt (P*H) X with he|he
    · refine ⟨0, fun y => ?_⟩
      rw [add_zero]
      constructor
      · rintro ⟨⟨h₁,h₂⟩,h₃⟩
        refine ⟨⟨h₁,h₂⟩,le_trans (mul_nonpos_of_nonneg_of_nonpos hr.1
          (sub_nonpos.mpr he)) (mul_nonneg hp h₁),?_⟩
        linarith only [mul_le_mul_of_nonneg_left h₂ hp,mul_nonneg
          (sub_nonneg.mpr hr.2) (sub_nonneg.mpr he)]
      exact fun h => ⟨h.1,(mul_le_mul_of_nonneg_left h.1.2 hp).trans he⟩
    have hP : 0<P := hp.lt_of_ne (by rintro hh;rw [← hh,zero_mul] at he;exact (not_lt.mpr hx.1) he)
    let c := ρ*(P*H-X)/P
    have hc : P*c=ρ*(P*H-X) := mul_div_cancel₀ _ hP.ne'
    refine ⟨c,fun y => ?_⟩
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      have hc' := mul_nonneg hr.1 (sub_nonneg.mpr he.le)
      have hz := mul_le_mul_of_nonneg_right hr.2 (sub_nonneg.mpr he.le)
      exact ⟨⟨nonneg_of_mul_nonneg_right (by linarith only [hc,hc',mul_nonneg hp h₁]) hP,
        le_of_mul_le_mul_left (by linarith only [hc,hz,h₃]) hP⟩,
        by linarith only [hc,mul_nonneg hp h₁],by linarith only [hc,h₃]⟩
    rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨nonneg_of_mul_nonneg_right (by linarith only [hc,h₃]) hP,
      le_of_mul_le_mul_left (by linarith only [hc,h₄,he]) hP⟩,by linarith only [hc,h₄]⟩
  simp [hx]

theorem fold_fiber (hg : 0≤γ) (he : 0≤e) (hr : ρ∈Icc (0:ℝ) 1) (u d : ℝ) :
    Fiber (blade u γ e d) (fold u γ e d ρ) := by
  intro x
  obtain ⟨c,hc⟩ := move_interval (X:=x) (H:=1+γ*d+(u-1)*x) hr (mul_nonneg hg he)
  refine ⟨c,fun z w hz hw h => ?_⟩
  simp only [blade,fold,LB.slice,mem_inter_iff,mem_setOf_eq,hz,hw,h]
  exact hc (z 1)

theorem fold_solid (hu : 0<u) (hg : 0≤γ) (he : 0≤e) (hd : 0≤d)
    (h : γ*e*(1+u)≤1) (hr : ρ∈Icc (0:ℝ) 1) : Solid (fold u γ e d ρ) := by
  have hb := (blade_solid hu hg he hd h).1
  exact ⟨fold_comp ..,fold_conv ..,hb.pos.trans_eq
    ((fold_fiber hg he hr u d).vol hb.compact (fold_comp ..))⟩

end Planar.OK
