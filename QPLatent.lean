import QPBase
import QLMoment
import QLPush

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


theorem latent_moments (x : ℝ) : Moments CX.noise (QL.A x) (V x) (QL.third x) :=
  ⟨by unfold QL.A QL.latent;fun_prop,by simpa using QL.A_int x (m:=1) (by decide),
    QL.A_int x (by decide),QL.A_int x (by decide),QL.A_mean x,QL.A_second x,QL.A_third x⟩

theorem latent_spec (k : ℕ) {d : ℝ} (hd : 0 < d) (hk : (k:ℝ)+1 ≤ d^2) :
    Spec (QL.raw k) (QL.blockN k d) (fun z => QL.A (((k:ℝ)+1)/d) z.1)
      (V (((k:ℝ)+1)/d)) (QL.third (((k:ℝ)+1)/d)) := by
  refine ⟨(QL.blockN_cont _ _).measurable,(latent_moments _).pull (mp_fst _ (raw k)),
    QL.density k d,-Real.log (2*d)+1/2-((k:ℝ)+1)/d/3,
    QL.density_meas _ _,QL.density_nn k hd,QL.shape hd hk,QL.push_noise k hd,?_⟩
  filter_upwards [QL.density_noise_pos k hd, QL.info_noise k hd] with z hz hw
  refine ⟨hz,?_⟩
  rw [hw,QL.A]
  ring

theorem exp_moments : Moments CX.noise (fun x => x-1) 1 2 := by
  have h := latent_moments 0
  have he : (fun x : ℝ => x-1) = fun x => 2 * QL.A 0 x := by ext;simp [QL.A];ring
  rw [he]
  refine ⟨measurable_const.mul h.meas,h.one.const_mul _,?_,?_,?_,?_,?_⟩
  · simp_rw [mul_pow]; exact h.two.const_mul _
  · simp_rw [mul_pow]; exact h.three.const_mul _
  · rw [integral_const_mul,h.mean,mul_zero]
  · simp_rw [mul_pow,integral_const_mul,h.variance];norm_num [V]
  · simp_rw [mul_pow,integral_const_mul,h.third];norm_num [QL.third]

theorem exp_spec : Spec CX.noise id (fun x => x-1) 1 2 := by
  let S := Ici (0:ℝ)
  let p := S.indicator (fun x => Real.exp (-x))
  have eq (x : ℝ) : 0 < p x ↔ x ∈ S := by by_cases hx : x ∈ S <;> simp [p,hx,Real.exp_pos]
  refine ⟨measurable_id,exp_moments,p,1,(Measurable.indicator (by fun_prop) measurableSet_Ici),
    indicator_nonneg (fun x _ => (Real.exp_pos _).le),?_,?_,?_⟩
  · simp only [eq,setOf_mem_eq]
    have hc : Convex ℝ S := convex_Ici _
    refine ⟨hc,?_⟩
    intro x hx y hy i j hi hj hij
    simp only [p,indicator_of_mem hx,indicator_of_mem hy,indicator_of_mem (hc hx hy hi hj hij),
      smul_neg,Real.log_exp,neg_add,le_refl]
  · rw [Measure.map_id,CX.noise,← withDensity_indicator measurableSet_Ici]
    congr 1
    ext x
    by_cases hx : x ∈ S <;> simp [p, S] at hx ⊢ <;> simp [hx]
  · filter_upwards [CX.noise_nonneg] with x hx
    simp [p,S,hx,Real.exp_pos]

end Planar.QP
