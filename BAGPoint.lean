import BAGGap
import BAQFrame
import BAQStrong
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAG
open Dimension ND NP NJ OP OT OQ BL HG
variable {n : ℕ} {A B C K Y : Set (Space n)} {a r b c t l d : ℝ}
  {S H J U : ℕ → Set (Space n)} {δ : ℕ → ℝ} {F : Dir n → ℝ}
  {ω : Dir n} {p : Dual n}
open Ref JS LU
variable {s u v y : ℝ} {f g : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {o w z x : Space n} {D N : ℝ}
open YR
variable {G : Dir n → ℝ} {P Q : ℕ → Space n → ℝ} {E : ℕ → Space n ≃L[ℝ] Space n}
  {O W : ℕ → Space n}

def factor (s u v : ℝ) := 2*T s u*T s v/(T s v-T s u)

theorem factor_pos (h : Roots n s u v) : 0<factor s u v :=
  div_pos (mul_pos (mul_pos (by norm_num) (T_pos s h.lo)) (T_pos s (h.lo.trans h.hi)))
    (sub_pos.mpr (T_strict s h.hi))

theorem factor_sq (s u v : ℝ) : factor s u v^2=OT.constant s u v := by
  unfold factor OT.constant
  ring

theorem intercept (h : Roots n s u v) (hy : 0<y) :
    2*alpha s u v 0 y-1=IK.offset (T s u/T s v)+factor s u v/T s y := by
  have ht := T_pos s (h.lo.trans h.hi)
  have hg := sub_pos.mpr (T_strict s h.hi)
  have he : IK.offset (T s u/T s v)= -(T s u+T s v)/(T s v-T s u) := by
    unfold IK.offset
    rw [one_add_div ht.ne',one_sub_div ht.ne']
    field_simp
    ring
  rw [he,BAQ.alpha_eq h le_rfl hy,factor]
  simp only [add_zero,mul_zero]
  ring

def costAt (s : ℝ) (K : Set (Space n)) (R L : Dir n → ℝ) (y : ℝ) :=
  ∫ ω, power K ω * |R ω/T s y-L ω| ∂σ n

theorem combine (hn : 0<n) (h : Roots n s u v) (hy : 0<y) (hk : PR.Solid K)
    (hz : 0∈interior K) (hd : ∀ j, 0<δ j) (ha : Good S) (hb : Good H)
    (h₁ : Diff S J δ (fun ω => power K ω*((2*alpha s u v 0 y-1)*F ω)))
    (h₂ : Diff U J δ (fun ω => power K ω*(IK.offset (T s u/T s v)*F ω+factor s u v*G ω)))
    (h₃ : Diff H U δ (fun ω => power K ω*(factor s u v/T s y*(b+nu K 0 ω x)))) :
    Tendsto (fun j => HG.delta (S j) (H j)/δ j) atTop
      (𝓝 (factor s u v*costAt s K (ICY.raw K F b x) G y)) := by
  have hh : Diff S H δ (fun ω => factor s u v*(power K ω*(ICY.raw K F b x ω/T s y-G ω))) := by
    unfold Diff at h₁ h₂ h₃
    refine ((h₁.sub h₂).sub h₃).congr (Eventually.of_forall fun _ _ => ?_) (fun ω => ?_)
    · simp only [←sub_div]
      ring_nf
    rw [intercept h hy,ICY.raw]
    ring
  have he := distance hn hd ha hb hh
  unfold costAt
  rw [←integral_const_mul]
  apply (show (∫ ω, |factor s u v*(power K ω*(ICY.raw K F b x ω/T s y-G ω))| ∂σ n) =
    (∫ ω, factor s u v*(power K ω*|ICY.raw K F b x ω/T s y-G ω|) ∂σ n) → _ from
    fun e => by rw [←e]; exact he)
  apply integral_congr_ae
  filter_upwards [sphere_touch hk hz] with ω hj
  rw [abs_mul,abs_mul,abs_of_pos (factor_pos h),abs_of_nonneg
    (show 0≤power K ω from (pow_pos (ray hk hz hj.nz).1 n).le)]

end Planar.BAG
