import Average

noncomputable section
open MeasureTheory Set
namespace Planar.Compare

def alpha (q : ℝ) := q/(q+1)
def line (a m t : ℝ) := a+m*t
def rate (q b : ℝ) (w : ℝ → ℝ) (t : ℝ) :=
  (w t - avg q w b)/(t-alpha q*b)
variable {q b x y : ℝ} {w : ℝ → ℝ}

theorem wt_int (hq : 0 < q) (hw : Nice w) : Integrable (wt q w) unitM := by
  simpa only [one_mul,wt] using hw.intPow (s:=q-1) (by linarith) 1

theorem line_nice (a m : ℝ) : Nice (line a m) := by
  have hn := (nice_const a).sub ((nice_const (-m)).mul
    (nice_mem (f := fun x : ℝ => x) measurable_id (fun _ h => ⟨h.1.le,h.2.le⟩)))
  simpa [line] using hn

theorem avg_line (hq : 0 < q) (a m : ℝ) (hx : x ∈ J) :
    avg q (line a m) x = a + alpha q*m*x := by
  have h := hx.1
  have i (r : ℝ) (hr : -1 < r) :
      IntervalIntegrable (fun t : ℝ => t^r) volume 0 x :=
    interval ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr)
      le_rfl h.le hx.2.le
  have e : (∫ t in (0:ℝ)..x, wt q (line a m) t) =
      ∫ t in (0:ℝ)..x, a*t^(q-1) + m*t^q := by
    rw [intervalIntegral.integral_of_le h.le,intervalIntegral.integral_of_le h.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hpow : t^(q-1)*t=t^q := by rw [← Real.rpow_add_one ht.1.ne',sub_add_cancel]
    unfold wt line
    linear_combination m*hpow
  have h1 : 0 < q+1 := by linarith
  rw [avg,e,intervalIntegral.integral_add ((i (q-1) (by linarith)).const_mul a)
    ((i q (by linarith)).const_mul m), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1 < q-1)),
    integral_rpow (Or.inl (by linarith : -1 < q)),sub_add_cancel,Real.zero_rpow hq.ne',
    Real.zero_rpow h1.ne',Real.rpow_add_one h.ne',alpha]
  have := Real.rpow_pos_of_pos h q
  field_simp
  ring

theorem avg_sub (hw : Integrable (wt q w) unitM) {v : ℝ → ℝ}
    (hv : Integrable (wt q v) unitM) (hx : x ∈ J) :
    avg q (fun t => w t - v t) x = avg q w x - avg q v x := by
  have e : wt q (fun t => w t - v t) = fun t => wt q w t - wt q v t := by
    funext t; simp only [wt, mul_sub]
  unfold avg
  rw [e, intervalIntegral.integral_sub (interval hw le_rfl hx.1.le hx.2.le)
    (interval hv le_rfl hx.1.le hx.2.le),mul_sub,sub_div]

theorem alpha_ok (hq : 0 < q) : 0 < alpha q ∧ alpha q < 1 := by
  unfold alpha
  exact ⟨by positivity, (div_lt_one (by positivity : 0 < q+1)).mpr (by linarith)⟩

theorem pos_den (hq : 0 < q) (hb : b ∈ J) (h : b ≤ x) : 0 < x-alpha q*b :=
  sub_pos.mpr ((mul_lt_of_lt_one_left hb.1 (alpha_ok hq).2).trans_le h)

theorem speed_eq (hq : 0 < q) (hx : x ∈ J) (w : ℝ → ℝ) :
    w x = avg q w x + x*speed q w x/q := by
  unfold speed
  have := hx.1
  field_simp

theorem Curve.support (hw : Curve q b w) (hq : 0 < q) (hx : x ∈ J) (hy : y ∈ J) :
    avg q w x + (y-x)*speed q w x ≤ avg q w y := by
  have h := hw.conv hq
  have d := avg_deriv hw.toKernel hx
  rcases lt_trichotomy x y with e|e|e
  · have p := h.le_slope_of_hasDerivAt hx hy e d
    rw [slope_def_field] at p
    linarith only [(le_div_iff₀ (sub_pos.mpr e)).mp p]
  · rw [e]; simp
  · have p := h.slope_le_of_hasDerivAt hy hx e d
    rw [slope_def_field] at p
    linarith only [(div_le_iff₀ (sub_pos.mpr e)).mp p]

theorem Curve.rate_inc (hw : Curve q b w) (hq : 0 < q) (hb : b ∈ J)
    (hx : x ∈ J) (hy : y ∈ J) (hbx : b ≤ x) (hxy : x < y) :
    rate q b w x < rate q b w y := by
  have h1 := hw.support hq hx hb
  have h2 := hw.support hq hx hy
  have h3 := (hw.rising hq).2 x hx y hy hbx hxy
  have e (s : ℝ) : (s-alpha q*b)*(1+1/q) = s+s/q-b := by
    unfold alpha
    have : 0 < q+1 := by linarith
    field_simp
    ring
  have p : rate q b w x ≤ (1+1/q)*speed q w x := by
    rw [rate, div_le_iff₀ (pos_den hq hb hbx), mul_comm _ (x-_),
      ← mul_assoc,e]
    have e1 := speed_eq hq hx w
    simp only [div_eq_mul_inv] at e1 ⊢
    linarith only [h1,e1]
  have h4 := mul_lt_mul_of_pos_left h3 (div_pos hy.1 hq)
  have h5 : (y-x)*rate q b w x ≤ (y-x)*((1+1/q)*speed q w x) :=
    mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hxy.le)
  have h6 : rate q b w x * (x-alpha q*b) = w x-avg q w b :=
    div_mul_cancel₀ _ (pos_den hq hb hbx).ne'
  change rate q b w x < (w y-avg q w b)/(y-alpha q*b)
  rw [lt_div_iff₀ (pos_den hq hb (hbx.trans hxy.le))]
  have ex := speed_eq hq hx w
  have ey := speed_eq hq hy w
  simp only [div_eq_mul_inv] at h4 h5 ex ey
  linarith only [h2,h4,h5,h6,ex,ey]

theorem Curve.barrier (hw : Curve q b w) (hq : 0 < q) (hb : b ∈ J)
    (hy : y ∈ J) (hby : b < y) :
    ∃ a m : ℝ, (∀ t ∈ Ioc (0:ℝ) b, 0 ≤ avg q (fun s => w s - line a m s) t) ∧
    avg q (fun s => w s - line a m s) b = 0 ∧
    (∀ t ∈ Ioo b y, w t < line a m t) ∧ w y = line a m y ∧
    (∀ t ∈ Ioo y 1, line a m t < w t) := by
  let m := rate q b w y
  let a := avg q w b - alpha q*m*b
  have h0 : speed q w b ≤ alpha q*m := by
    have e : speed q w b = alpha q*rate q b w b := by
      have h := pos_den hq hb le_rfl
      have h1 : (0:ℝ) < q+1 := by linarith
      have hb0 := hb.1
      unfold rate speed
      rw [← mul_div_assoc, div_eq_div_iff hb0.ne' h.ne']
      unfold alpha
      field_simp
      ring_nf
      simp
    exact e.le.trans (mul_le_mul_of_nonneg_left
      (hw.rate_inc hq hb hb hy le_rfl hby).le (alpha_ok hq).1.le)
  have eq (t) (ht : t ∈ J) :
      avg q (fun s => w s-line a m s) t = avg q w t - (a+alpha q*m*t) := by
    rw [avg_sub hw.int (wt_int hq (line_nice a m)) ht,avg_line hq a m ht]
  refine ⟨a,m,?_,?_,?_,?_,?_⟩
  · intro t ht
    have ht' : t ∈ J := ⟨ht.1,ht.2.trans_lt hb.2⟩
    rw [eq t ht']
    unfold a
    linarith only [hw.support hq hb ht',mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht.2)]
  · rw [eq b hb]; unfold a; ring
  · intro t ht
    have h : rate q b w t < m :=
      hw.rate_inc hq hb ⟨hb.1.trans ht.1,ht.2.trans hy.2⟩ hy ht.1.le ht.2
    rw [rate,div_lt_iff₀ (pos_den hq hb ht.1.le)] at h
    unfold line a
    linarith only [h]
  · have h : m * (y-alpha q*b) = w y-avg q w b :=
      div_mul_cancel₀ _ (pos_den hq hb hby.le).ne'
    unfold line a
    linarith only [h]
  · intro t ht
    have h : m < rate q b w t := hw.rate_inc hq hb hy ⟨hy.1.trans ht.1,ht.2⟩ hby.le ht.1
    rw [rate,lt_div_iff₀ (pos_den hq hb (hby.trans ht.1).le)] at h
    unfold line a
    linarith only [h]

end Planar.Compare
