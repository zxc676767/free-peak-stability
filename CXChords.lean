import CXArc

/-! Crossings for a translated profile. We interpolate simultaneously
in transformed time and in its translate, then pass back from the
difference of the two radii to the difference of nth powers. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.CX
open Ref

theorem gap_pow {u v w r : ℝ} (n : ℕ) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hu : v ≤ u) (hw : u ≤ w) (hg : u-v ≤ w-r) :
    u^n - v^n ≤ w^n - r^n := by
  rcases le_total r v with hl|hl
  · exact sub_le_sub (pow_le_pow_left₀ (hv.trans hu) hw n)
      (pow_le_pow_left₀ hr hl n)
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mul_le_mul ih hl hv ((sub_nonneg.mpr (pow_le_pow_left₀ hv hu n)).trans ih)
    have h₂ := mul_le_mul (pow_le_pow_left₀ (hv.trans hu) hw n) hg
      (sub_nonneg.mpr hu) (pow_nonneg ((hv.trans hu).trans hw) n)
    rw [pow_succ,pow_succ,pow_succ,pow_succ]
    linarith only [h₁,h₂]

theorem chord_weights {s d x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b=1 ∧
      a*T s (x-d)+b*T s (z-d) = T s (y-d) ∧
      a*T s x+b*T s z = T s y := by
  let u := T s (x-d)
  let v := T s (y-d)
  let w := T s (z-d)
  have hu : u < v := T_strict s (sub_lt_sub_right hxy _)
  have hv : v < w := T_strict s (sub_lt_sub_right hyz _)
  have hp := sub_pos.mpr (hu.trans hv)
  let a := (w-v)/(w-u)
  let b := (v-u)/(w-u)
  have he : a+b=1 := by
    unfold a b
    rw [← add_div,show w-v+(v-u) = w-u by ring,div_self hp.ne']
  have hn : a*u+b*w = v := by
    unfold a b
    field_simp
    ring
  refine ⟨a,b,div_pos (sub_pos.mpr hv) hp,div_pos (sub_pos.mpr hu) hp,he,hn,?_⟩
  have ht (p : ℝ) : T s p = T s d + Real.exp (-s*d) * T s (p-d) := by
    rw [← T_add,show d+(p-d) = p by ring]
  change a*T s (x-d)+b*T s (z-d) = T s (y-d) at hn
  rw [ht x,ht z,ht y,← hn]
  linarith only [congrArg (fun k => k * T s d) he]

variable {F D : ℝ → ℝ} {n : ℕ} {s c d x y z : ℝ}

theorem Rep.negative (hr : Rep D F s c d n) (h : Arc s F)
    (hn : 0 < n) (hc : 0 < c) (hd : 0 ≤ d) (hx : d < x) :
    D x < 0 ↔ c*T s x - F (x-d) < 0 := by
  have hp := mul_pos hc (T_pos s (hd.trans_lt hx))
  have hq := h.pos _ (sub_pos.mpr hx)
  rw [sub_neg,← pow_lt_pow_iff_left₀ hp.le hq.le hn.ne',
    ← sub_neg (a:=(c*T s x)^n) (b:=(F (x-d))^n),← hr x hx]
  exact ⟨fun hl => mul_neg_of_pos_of_neg (Real.exp_pos _) hl,
    fun hl => neg_of_mul_neg_right hl (Real.exp_pos _).le⟩

theorem Arc.gap_chord (h : Arc s F) (c : ℝ) (hx : d < x) (hxy : x < y) (hyz : y < z) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b=1 ∧
      c*T s y-F (y-d) ≤ a*(c*T s x-F (x-d))+b*(c*T s z-F (z-d)) := by
  obtain ⟨a,b,ha,hb,he,ht,hw⟩ := chord_weights (s:=s) (d:=d) hxy hyz
  have hd := h.chord _ _ _ a b (sub_pos.mpr hx) (sub_pos.mpr (hx.trans (hxy.trans hyz)))
    (sub_pos.mpr (hx.trans hxy)) ha.le hb.le he ht
  refine ⟨a,b,ha,hb,he,?_⟩
  rw [← hw]
  linarith only [hd]

theorem Rep.middle (hr : Rep D F s c d n) (h : Arc s F) (hn : 0 < n) (hc : 0 < c)
    (hd : 0 ≤ d) (x y z : ℝ) (hx : d < x) (hxy : x < y) (hyz : y < z)
    (h1 : D x < 0) (h2 : D z < 0) : D y < 0 := by
  obtain ⟨a,b,ha,hb,_,hh⟩ := h.gap_chord c hx hxy hyz
  apply (hr.negative h hn hc hd (hx.trans hxy)).mpr
  exact hh.trans_lt (add_neg (mul_neg_of_pos_of_neg ha ((hr.negative h hn hc hd hx).mp h1))
    (mul_neg_of_pos_of_neg hb ((hr.negative h hn hc hd (hx.trans (hxy.trans hyz))).mp h2)))

theorem Rep.tail (hr : Rep D F s c d n) (h : Arc s F) (hn : 0 < n) (hc : 0 < c)
    (hd : 0 ≤ d) (x y z : ℝ) (hx : d < x) (hxy : x < y) (hyz : y < z)
    (h1 : D x < 0) (h2 : 0 ≤ D y) : Real.exp y * D y ≤ Real.exp z * D z := by
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have hg := (hr.negative h hn hc hd hx).mp h1
  have hk : 0 ≤ c*T s y-F (y-d) := not_lt.mp
    (fun hlt => (not_lt.mpr h2) ((hr.negative h hn hc hd hy).mpr hlt))
  obtain ⟨a,b,ha,hb,he,ht⟩ := h.gap_chord c hx hxy hyz
  rw [hr y hy,hr z hz]
  apply gap_pow n (h.pos _ (sub_pos.mpr hy)).le (h.pos _ (sub_pos.mpr hz)).le
    (sub_nonneg.mp hk) (mul_le_mul_of_nonneg_left (T_strict s hyz).le hc.le)
  have hv : b*(c*T s y-F (y-d)) ≤ c*T s y-F (y-d) :=
    mul_le_of_le_one_left hk (by linarith only [he,ha])
  exact le_of_mul_le_mul_left (hv.trans (ht.trans
    (le_of_lt (add_lt_of_neg_left _ (mul_neg_of_pos_of_neg ha hg))))) hb

end Planar.CX