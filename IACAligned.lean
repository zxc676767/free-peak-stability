import IACObstacle
import ORCentering
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}
open KY
variable {A : ℝ} {D : Dual n → ℝ}

variable {J : ℕ → Set (Space n)} {t : ℝ}

theorem aligned_bodies (h : OP.Aligned K S H J d F) : ∀ j, PR.Solid (J j) := by
  intro j
  rw [h.midpoint j,OP.mid,OR.mid_segment]
  exact OQ.middle (h.left j) (h.right j)

theorem segment_point {U V : Set (Space n)} (hu : PR.Solid U) (hv : PR.Solid V)
    (h : C=OP.mid U V) (hw : Touch C ω.1 (nu C 0 ω))
    (hd : 0<δ) (ht : t∈Icc (0:ℝ) 1) (hx : x∈ON.segment U V t)
    (F : Dir n → ℝ) :
    violation C x δ (fun w => (2*t-1)*F w) ω ≤
      |(supVal V (nu C 0 ω)-supVal U (nu C 0 ω))/(2*δ)-F ω| := by
  let p := nu C 0 ω
  have he : supVal C p=1 := hw.support
  rw [h,OP.mid,OR.mid_segment,OQ.support hu hv (by constructor <;> norm_num)] at he
  have hi := sup_mem (OQ.stable hu hv ht) hx p
  rw [OQ.support hu hv ht] at hi
  have hj : (p x-1)/δ≤(2*t-1)*((supVal V p-supVal U p)/(2*δ)) := by
    rw [←mul_div_assoc,div_le_div_iff₀ hd (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hi hd.le,congrArg (fun y => y*δ) he]
  refine max_le ?_ (abs_nonneg _)
  refine (sub_le_sub_right hj _).trans ?_
  rw [←mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
    ⟨by linarith only [ht.1],by linarith only [ht.2]⟩)

theorem aligned_violation [Nontrivial (Space n)] (h : OP.Aligned K S H J d F)
    (ht : t∈Icc (0:ℝ) 1) (hm : ∀ᶠ j in atTop, Z j∈ON.segment (S j) (H j) t) :
    Tendsto (fun j => ∫ ω, violation (J j) (Z j) (d j) (fun w => (2*t-1)*F w) ω ∂σ n)
      atTop (𝓝 0) := by
  have hs := aligned_bodies h
  obtain ⟨_,_,hss⟩ := PC.inner h.body h.center hs h.nearC
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  let L := ∫ _ : Dir n, (1:ℝ) ∂σ n
  have hc : Continuous (fun ε : ℝ => ε*L) := by fun_prop
  have h₁ : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε*L<e :=
    hc.continuousWithinAt.tendsto.eventually_lt_const (by simpa using he)
  obtain ⟨ε,hε,hε'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin).and h₁).exists
  have h₂ := (h.trace.const_mul (1/ε)).const_add (ε*L)
  rw [mul_zero,add_zero] at h₂
  filter_upwards [hm,hss,h₂.eventually_lt_const hε'] with j hj hj' h₂'
  have hi := OR.integrable_loss (h.left j) (h.right j) (hs j) hj'.1 (good_two h.square) (2*d j)
  have hf := (h.square.integrable (by norm_num)).const_mul (2*t-1)
  have hv := obstacle_integrable (hs j) hj'.1 hf (Z j) (d j)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => le_max_right _ _))]
  refine lt_of_le_of_lt ?_ h₂'
  unfold L error
  rw [←integral_const_mul,←integral_const_mul,←integral_add
    ((integrable_const 1).const_mul ε) (hi.const_mul (1/ε))]
  refine integral_mono_ae hv (((integrable_const 1).const_mul ε).add (hi.const_mul _)) ?_
  filter_upwards [sphere_touch (hs j) hj'.1] with ω hω
  refine (segment_point (h.left j) (h.right j) (h.midpoint j) hω (h.pos j) ht hj F).trans ?_
  unfold OQ.loss
  generalize |(supVal (H j) (nu (J j) 0 ω)-supVal (S j) (nu (J j) 0 ω))/(2*d j)-F ω|=a
  rw [mul_one,div_mul_eq_mul_div,add_div' _ _ _ hε.ne',le_div_iff₀ hε]
  nlinarith only [sq_nonneg (a-ε),sq_nonneg a,sq_nonneg ε]

end Planar.IAC
