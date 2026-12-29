import Z7LCov
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z7
open JA
set_option maxHeartbeats 900000
local notation "I" => Ioo (0:ℝ) 1
attribute [local instance] uprob
variable {X Y H W : ℝ → ℝ} {x y : ℝ}


def ramp (a b t : ℝ) := max (t-a) 0 - max (t-b) 0

theorem ramp_meas (a b : ℝ) : Measurable (ramp a b) := by unfold ramp; fun_prop

theorem ramp_one {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    0 ≤ ramp a b t ∧ ramp a b t ≤ b-a := by
  unfold ramp
  constructor
  · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  apply sub_le_iff_le_add.mpr
  exact max_le (by linarith [le_max_left (t-b) 0]) (by linarith [le_max_right (t-b) 0])

theorem ramp_flip (a b t : ℝ) : ramp (-b) (-a) (-t) = b-a-ramp a b t := by
  unfold ramp
  simp only [max_def]
  split_ifs <;> linarith

theorem ramp_int (ix : Integrable X unitM) (a b : ℝ) :
    Integrable (fun t => ramp a b (X t)) unitM :=
  (((ix.sub (integrable_const a)).sup (integrable_const 0)).sub
    ((ix.sub (integrable_const b)).sup (integrable_const 0)))

theorem ramp_mul (ix : Integrable X unitM) (hab : x ≤ y) :
    Integrable (fun t => X t * ramp x y (X t)) unitM := by
  refine (ix.norm.mul_const (y-x)).mono'
    (ix.aestronglyMeasurable.mul (ramp_int ix x y).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul,Real.norm_of_nonneg (ramp_one hab _).1]
  exact mul_le_mul_of_nonneg_left (ramp_one hab _).2 (norm_nonneg _)

structure Pair (X Y : ℝ → ℝ) : Prop where
  ix : Integrable X unitM
  iy : Integrable Y unitM
  sx : Integrable (fun t => X t ^ 2) unitM
  sy : Integrable (fun t => Y t ^ 2) unitM
  zx : ∫ t, X t ∂unitM = 0
  zy : ∫ t, Y t ∂unitM = 0
  xy : ∀ u ∈ I, ∀ v ∈ I, X u < X v → Y u ≤ Y v ∧ X u - Y u ≤ X v - Y v
  tie : ∀ u ∈ I, ∀ v ∈ I, X u = X v → Y u = Y v
  yx : ∀ u ∈ I, ∀ v ∈ I, Y u < Y v → X u - Y u ≤ X v - Y v

theorem Pair.neg (h : Pair X Y) : Pair (fun u => -X u) (fun u => -Y u) := by
  refine ⟨h.ix.neg,h.iy.neg,by simpa only [neg_sq] using h.sx,by simpa only [neg_sq] using h.sy,
    by rw [integral_neg,h.zx,neg_zero],by rw [integral_neg,h.zy,neg_zero],?_,?_,?_⟩
  · intro u hu v hv l
    obtain ⟨a,b⟩ := h.xy v hv u hu (neg_lt_neg_iff.mp l)
    constructor <;> linarith
  · intro u hu v hv l
    exact congrArg Neg.neg (h.tie u hu v hv (neg_inj.mp l))
  · intro u hu v hv l
    linarith only [h.yx v hv u hu (neg_lt_neg_iff.mp l)]

def second (X : ℝ → ℝ) := ∫ t, X t ^ 2 ∂unitM
def price (X : ℝ → ℝ) (a b : ℝ) := ∫ t, X t * ramp a b (X t) ∂unitM

theorem Pair.low (h : Pair X Y) {u : ℝ} (hu : u ∈ I) (hab : x ≤ y)
    (hl : Y u ≤ x) (hr : y ≤ X u) :
    price X x y ≤ second X - second Y := by
  let D := fun t => X t - Y t
  let W := fun t => D t - ramp x y (X t)
  have ih : Integrable D unitM := h.ix.sub h.iy
  have zh : ∫ t, D t ∂unitM = 0 := by
    simp only [D,integral_sub h.ix h.iy,h.zx,h.zy,sub_zero]
  have ir := ramp_int h.ix x y
  have iw : Integrable W unitM := ih.sub ir
  have zw : (∫ t, W t ∂unitM) ≤ 0 := by
    rw [show (∫ t, W t ∂unitM) = (∫ t,D t ∂unitM) - ∫ t, ramp x y (X t) ∂unitM
        from integral_sub ih ir,zh]
    exact sub_nonpos.mpr (integral_nonneg fun t => (ramp_one hab (X t)).1)
  have ixy : Integrable (fun t => X t * Y t) unitM := by
    refine (h.sx.add h.sy).mono' (h.ix.aestronglyMeasurable.mul h.iy.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs,Pi.add_apply,abs_le]
    constructor <;> nlinarith [sq_nonneg (X t - Y t),sq_nonneg (X t + Y t)]
  have ixh : Integrable (fun t => X t * D t) unitM := by
    simpa only [D,mul_sub,← pow_two,Pi.sub_def] using h.sx.sub ixy
  have iyh : Integrable (fun t => Y t * D t) unitM := by
    simpa only [D,mul_sub,mul_comm (Y _) (X _),← pow_two,Pi.sub_def] using ixy.sub h.sy
  have irx := ramp_mul h.ix hab
  have ixw : Integrable (fun t => X t * W t) unitM := by
    simp only [W,mul_sub]
    exact ixh.sub irx
  have hm : ∀ j ∈ I, ∀ k ∈ I, X j < X k → W k < 0 → W j ≤ W k := by
    intro j hj k hk lt neg
    have l : X k < x := by
      apply lt_of_not_ge
      intro hh
      apply neg.not_le
      change 0 ≤ X k - Y k - ramp x y (X k)
      rcases lt_trichotomy (X k) (X u) with e|e|e
      · have yk := (h.xy k hk u hu e).1
        unfold ramp
        rw [max_eq_left (sub_nonneg.mpr hh)]
        linarith [le_max_right (X k-y) 0]
      · rw [h.tie k hk u hu e]
        linarith [(ramp_one hab (X k)).2]
      linarith [(h.xy u hu k hk e).2,(ramp_one hab (X k)).2]
    have hz (t) (ht : X t < x) : W t = X t - Y t := by
      simp [W,D,ramp,max_eq_right (sub_nonpos.mpr ht.le),
        max_eq_right (sub_nonpos.mpr (ht.le.trans hab))]
    rw [hz _ l,hz _ (lt.trans l)]
    exact (h.xy j hj k hk lt).2
  have hw := poscov h.ix iw ixw h.zx zw hm
  have hy := poscov h.iy ih iyh h.zy zh.le (fun j hj k hk jk _ => h.yx j hj k hk jk)
  have he : ∀ t, X t*W t = X t^2-Y t^2-Y t*D t-X t*ramp x y (X t) := by
    intro t; unfold W D; ring
  simp_rw [he] at hw
  have ia : Integrable (fun t => X t^2-Y t^2) unitM := h.sx.sub h.sy
  have ib : Integrable (fun t => X t^2-Y t^2-Y t*D t) unitM := ia.sub iyh
  rw [integral_sub ib irx,integral_sub ia iyh,integral_sub h.sx h.sy] at hw
  unfold price second
  linarith only [hw,hy]


theorem Pair.high (h : Pair X Y) {u : ℝ} (hu : u ∈ I) (hab : x ≤ y)
    (hl : X u ≤ x) (hr : y ≤ Y u) :
    price X x y ≤ second X - second Y := by
  have hh := h.neg.low hu (neg_le_neg hab) (neg_le_neg hr) (neg_le_neg hl)
  have hx (t) : -X t * ramp (-y) (-x) (-X t) = X t*ramp x y (X t)-X t*(y-x) := by
    rw [ramp_flip]; ring
  unfold price second at *
  simp only [hx,neg_sq,integral_sub (ramp_mul h.ix hab) (h.ix.mul_const (y-x)),
    integral_mul_const,h.zx,zero_mul,sub_zero] at hh
  exact hh

end Planar.Z7
