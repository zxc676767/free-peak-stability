import Chord

/-! A chord barrier from convexity of the weighted averages alone.
Strict convexity is needed only on the final open interval. -/

noncomputable section
open MeasureTheory Set
namespace Planar.Compare
variable {q b x y : ℝ} {w : ℝ → ℝ}

theorem Kernel.support (hw : Kernel q w) (h : ConvexOn ℝ J (avg q w)) (hx : x ∈ J) (hy : y ∈ J) :
    avg q w x + (y-x)*speed q w x ≤ avg q w y := by
  have d := avg_deriv hw hx
  rcases lt_trichotomy x y with e|e|e
  · have p := h.le_slope_of_hasDerivAt hx hy e d
    rw [slope_def_field] at p
    linarith only [(le_div_iff₀ (sub_pos.mpr e)).mp p]
  · rw [e]; simp
  · have p := h.slope_le_of_hasDerivAt hy hx e d
    rw [slope_def_field] at p
    linarith only [(div_le_iff₀ (sub_pos.mpr e)).mp p]

theorem Kernel.rate_pair (hw : Kernel q w) (hc : ConvexOn ℝ J (avg q w)) (hq : 0 < q) (hb : b ∈ J)
    (hx : x ∈ J) (hy : y ∈ J) (hbx : b ≤ x) (hxy : x < y) :
    rate q b w x ≤ rate q b w y ∧
    (StrictConvexOn ℝ (Ioo b 1) (avg q w) → b < x → rate q b w x < rate q b w y) := by
  have h1 := hw.support hc hx hb
  have h2 := hw.support hc hx hy
  have h3 : speed q w x ≤ speed q w y := by
    rw [← (avg_deriv hw hx).deriv,← (avg_deriv hw hy).deriv]
    exact hc.monotoneOn_deriv (fun t ht => (avg_deriv hw ht).differentiableAt) hx hy hxy.le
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
  have h4 := mul_le_mul_of_nonneg_left h3 (div_pos hy.1 hq).le
  have h5 : (y-x)*rate q b w x ≤ (y-x)*((1+1/q)*speed q w x) :=
    mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hxy.le)
  have h6 : rate q b w x * (x-alpha q*b) = w x-avg q w b :=
    div_mul_cancel₀ _ (pos_den hq hb hbx).ne'
  have ex := speed_eq hq hx w
  have ey := speed_eq hq hy w
  simp only [div_eq_mul_inv] at h4 h5 ex ey
  constructor
  · change rate q b w x ≤ (w y-avg q w b)/(y-alpha q*b)
    rw [le_div_iff₀ (pos_den hq hb (hbx.trans hxy.le))]
    linarith only [h2,h4,h5,h6,ex,ey]
  · intro hs hbx'
    have hs' : speed q w x < speed q w y := by
      rw [← (avg_deriv hw hx).deriv,← (avg_deriv hw hy).deriv]
      have sub : Ioo b (1:ℝ) ⊆ J := Ioo_subset_Ioo hb.1.le le_rfl
      exact hs.strictMonoOn_deriv (fun t ht => (avg_deriv hw (sub ht)).differentiableAt)
        ⟨hbx',hx.2⟩ ⟨hbx'.trans hxy,hy.2⟩ hxy
    have h4' := mul_lt_mul_of_pos_left hs' (div_pos hy.1 hq)
    simp only [div_eq_mul_inv] at h4'
    change rate q b w x < (w y-avg q w b)/(y-alpha q*b)
    rw [lt_div_iff₀ (pos_den hq hb (hbx.trans hxy.le))]
    linarith only [h2,h4',h5,h6,ex,ey]

theorem Kernel.barrier (hw : Kernel q w) (hc : ConvexOn ℝ J (avg q w)) (hq : 0 < q) (hb : b ∈ J)
    (hy : y ∈ J) (hby : b < y) :
    ∃ a m : ℝ, (∀ t ∈ Ioc (0:ℝ) b, 0 ≤ avg q (fun s => w s - line a m s) t) ∧
    avg q (fun s => w s - line a m s) b = 0 ∧
    (∀ t ∈ Ioo b y, w t ≤ line a m t) ∧ w y = line a m y ∧
    (∀ t ∈ Ioo y 1, line a m t ≤ w t) ∧
    (StrictConvexOn ℝ (Ioo b 1) (avg q w) → ∀ t ∈ Ioo b y, w t < line a m t) := by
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
      (hw.rate_pair hc hq hb hb hy le_rfl hby).1 (alpha_ok hq).1.le)
  have eq (t) (ht : t ∈ J) :
      avg q (fun s => w s-line a m s) t = avg q w t - (a+alpha q*m*t) := by
    rw [avg_sub hw.int (wt_int hq (line_nice a m)) ht,avg_line hq a m ht]
  refine ⟨a,m,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    have ht' : t ∈ J := ⟨ht.1,ht.2.trans_lt hb.2⟩
    rw [eq t ht']
    unfold a
    linarith only [hw.support hc hb ht',mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht.2)]
  · rw [eq b hb]; unfold a; ring
  · intro t ht
    have h : rate q b w t ≤ m :=
      (hw.rate_pair hc hq hb ⟨hb.1.trans ht.1,ht.2.trans hy.2⟩ hy ht.1.le ht.2).1
    rw [rate,div_le_iff₀ (pos_den hq hb ht.1.le)] at h
    unfold line a
    linarith only [h]
  · have h : m * (y-alpha q*b) = w y-avg q w b :=
      div_mul_cancel₀ _ (pos_den hq hb hby.le).ne'
    unfold line a
    linarith only [h]
  · intro t ht
    have h : m ≤ rate q b w t :=
      (hw.rate_pair hc hq hb hy ⟨hy.1.trans ht.1,ht.2⟩ hby.le ht.1).1
    rw [rate,le_div_iff₀ (pos_den hq hb (hby.trans ht.1).le)] at h
    unfold line a
    linarith only [h]
  · intro hs t ht
    have h : rate q b w t < m :=
      (hw.rate_pair hc hq hb ⟨hb.1.trans ht.1,ht.2.trans hy.2⟩ hy ht.1.le ht.2).2 hs ht.1
    rw [rate,div_lt_iff₀ (pos_den hq hb ht.1.le)] at h
    unfold line a
    linarith only [h]

end Planar.Compare
