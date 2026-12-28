import FSRaw
import MTWeight

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

abbrev I := Ioi (0:ℝ)

structure Mix (s : ℝ) (R : ℝ → ℝ) (α β : ℝ) (A : ℝ → ℝ) : Prop where
  adm : MT.Adm (BP.interval s) R
  na : 0 ≤ α
  nb : 0 ≤ β
  meas : Measurable A
  nn : ∀ t, 0 ≤ A t
  rep : MT.Parts (BP.interval s) R α β (fun u => T s (A u))

theorem mixture (hr : MT.Adm (BP.interval s) R) : ∃ α β A, Mix s R α β A := by
  obtain ⟨α,β,A,hα,hβ,hm,hn,he⟩ := hr.represent (MT.domain s)
  refine ⟨α,β,BP.time s ∘ A,hr,hα,hβ,(time_meas s).comp hm,?_,?_⟩
  · intro u
    rcases hn u with hz|hp
    · simp [hz,BP.time]
    exact (MT.time_pos hp).le
  have hx : (fun u => T s ((BP.time s ∘ A) u)) = A := by
    funext u
    rcases hn u with hz|hp
    · simp [hz,BP.time,T_zero]
    exact T_time hp
  rw [hx];exact he

theorem adm_int (hr : MT.Adm (BP.interval s) R) (hs : 0 < 1+s) (hn : n ≤ 2) :
    Integrable (fun y => R (T s y)*y^n) noise := by
  obtain ⟨C,hC,hb⟩ := hr.bound (MT.domain s)
  have hc := (hr.cont (MT.domain s)).comp (T_continuous s).continuousOn
    (show MapsTo (T s) I (BP.interval s) from fun _ ht => PR.time_mem s ht)
  have hi : AEStronglyMeasurable (R ∘ T s) noise :=
    (hc.aestronglyMeasurable measurableSet_Ioi).mono_ac (by
      rw [noise,← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ:=volume))]
      exact withDensity_absolutelyContinuous _ _)
  refine (((noise_int_nat n).add (lin_int_pow hs hn)).const_mul C).mono'
    (hi.mul (measurable_id.pow_const n).aestronglyMeasurable) ?_
  filter_upwards [ae_pos] with y hy
  have ht := PR.time_mem s hy
  rw [Real.norm_of_nonneg (mul_nonneg (hr.nn _ ht) (pow_pos hy _).le),Pi.add_apply]
  convert mul_le_mul_of_nonneg_right (hb _ ht) (pow_pos hy n).le using 1
  ring

variable (h : Mix s R α β A)
include h

theorem Mix.swap (hs : 0 < 1+s) (hn : n ≤ 2) :
    IntegrableOn (fun u => cap s (A u) n) I ∧
    raw s R n = α*n.factorial + β*lin s n + ∫ u in I, cap s (A u) n := by
  let f := fun y u => min (T s y) (T s (A u)) * y^n
  have hi : Integrable (Function.uncurry f) (noise.prod (volume.restrict I)) := by
    have hm : Measurable (Function.uncurry f) :=
      (((T_continuous s).measurable.comp measurable_fst).min
        ((T_continuous s).measurable.comp (h.meas.comp measurable_snd))).mul
          (measurable_fst.pow_const n)
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_pos] with y hy
      exact (h.rep _ (PR.time_mem s hy)).1.integrable.mul_const (y^n)
    apply (adm_int h.adm hs hn).mono' hm.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [ae_pos] with y hy
    have ht := PR.time_mem s hy
    have hn' (u : ℝ) : 0 ≤ f y u := by
      have hp := (T_strict s).monotone (h.nn u)
      rw [T_zero] at hp
      exact mul_nonneg (le_min (T_pos s hy).le hp) (pow_pos hy n).le
    change ‖∫ u in I, ‖f y u‖‖ ≤ _
    simp_rw [Real.norm_of_nonneg (hn' _)]
    rw [Real.norm_of_nonneg (integral_nonneg hn')]
    unfold f
    rw [integral_mul_const,(h.rep _ ht).2]
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (add_nonneg h.na (mul_nonneg h.nb (T_pos s hy).le))) (pow_pos hy n).le
  have hj : Integrable (fun y => α*y^n+β*(T s y*y^n)) noise :=
    ((noise_int_nat n).const_mul _).add ((lin_int_pow hs hn).const_mul _)
  refine ⟨hi.integral_prod_right,?_⟩
  calc
    raw s R n = ∫ y, α*y^n+β*(T s y*y^n)+(∫ u in I, f y u) ∂noise := by
      apply integral_congr_ae
      filter_upwards [ae_pos] with y hy
      unfold f
      rw [(h.rep _ (PR.time_mem s hy)).2,integral_mul_const]
      ring
    _ = _ := by
      have hi' : Integrable (fun y => ∫ u in I, f y u) noise := hi.integral_prod_left
      rw [integral_add hj hi',integral_add ((noise_int_nat n).const_mul α)
        ((lin_int_pow hs hn).const_mul β),integral_const_mul,integral_const_mul,noise_nat,
        integral_integral_swap (f:=f) hi]
      rfl

end Planar.FS
