import VCProduct

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.V.Cmp
open BP Ref ND Dimension CX BL
variable {n : ℕ} {s c m x y t z a b d u v r K : ℝ} {f g : Space n → ℝ}
  {D F G P Q : ℝ → ℝ}


theorem isolate (h : Pattern D a b) (hk : 0 ≤ K) (hD : ∀ x, -D x ≤ K)
    (hr : 0 < r) (x : ℝ) :
    r^2*(|D x|-D x) ≤ (2*r^2*K)*(box a r x+box b r x) + 2*product a b D x := by
  have hh := sign h x
  have hc : 0 ≤ 2*r^2*K := by positivity
  have hi := mul_nonneg hc (add_nonneg (box_nn a r x) (box_nn b r x))
  rcases le_total 0 (D x) with hp|hp
  · rw [abs_of_nonneg hp,sub_self,mul_zero]
    exact add_nonneg hi (by positivity)
  rw [abs_of_nonpos hp]
  by_cases he : |x-a| < r ∨ |x-b| < r
  · have hb : 1 ≤ box a r x + box b r x := by
      rcases he with he|he
      · rw [box_one he];exact le_add_of_nonneg_right (box_nn _ _ _)
      rw [box_one he];exact le_add_of_nonneg_left (box_nn _ _ _)
    linarith only [mul_le_mul_of_nonneg_left hb hc,hh,
      mul_le_mul_of_nonneg_left (hD x) (sq_nonneg r)]
  push_neg at he
  have ht : r^2 ≤ |x-a| * |x-b| := by
    rw [sq];exact mul_le_mul he.1 he.2 hr.le (abs_nonneg _)
  have hl : product a b D x = -D x * (|x-a| * |x-b|) := by
    rw [← abs_of_nonneg hh]
    unfold product
    rw [abs_mul,abs_mul,abs_of_nonpos hp,mul_assoc]
  rw [hl]
  linarith only [hi,mul_le_mul_of_nonneg_left ht (neg_nonneg.mpr hp)]

theorem isolate_int (h : Pattern D a b) (hd : Balanced D)
    (hs : Integrable (fun t => D t*t^2))
    (hk : 0 ≤ K) (hD : ∀ x, -D x ≤ K) (hr : 0 < r) :
    r^2 * (∫ x, |D x|) ≤ 8*r^3*K + 2*(∫ x,D x*x^2) := by
  obtain ⟨hi,he⟩ := identity hd hs a b
  have hf : Integrable (fun t => |D t|-D t) := hd.int.abs.sub hd.int
  have hg : Integrable (fun x => box a r x + box b r x) := (box_int a r).add (box_int b r)
  have hi' := hi.const_mul 2
  have hg' := hg.const_mul (2*r^2*K)
  have hle : (∫ x,r^2*(|D x|-D x)) ≤
      ∫ x, (2*r^2*K)*(box a r x+box b r x) + 2*product a b D x :=
    integral_mono (hf.const_mul _) (hg'.add hi') (isolate h hk hD hr)
  rw [integral_const_mul,integral_sub hd.int.abs hd.int,hd.mass,sub_zero,integral_add hg' hi',
    integral_const_mul,integral_const_mul,integral_add (box_int a r) (box_int b r),
    box_mass a hr,box_mass b hr,he] at hle
  exact hle.trans_eq (by ring)

theorem cubic (h : Pattern D a b) (hd : Balanced D)
    (hs : Integrable (fun t => D t*t^2)) (hk : 0 ≤ K) (hD : ∀ x, -D x ≤ K) :
    ((∫ x, |D x|)/2)^3 ≤ 128*K^2*(∫ x,D x*x^2) := by
  have hq : 0 ≤ ∫ x,D x*x^2 := by
    rw [← (identity hd hs a b).2]
    exact integral_nonneg (sign h)
  have h0 : 0 ≤ ∫ x, |D x| := integral_nonneg (fun _ => abs_nonneg _)
  rcases h0.eq_or_lt with ht|ht
  · rw [← ht,zero_div,zero_pow (by decide : 3 ≠ 0)]
    positivity
  have hp : 0 < K := by
    refine lt_of_le_of_ne hk ?_
    intro e
    have hf : (fun x => |D x|) = D := by
      ext x
      exact abs_of_nonneg (neg_nonpos.mp ((hD x).trans_eq e.symm))
    rw [hf,hd.mass] at ht
    exact lt_irrefl _ ht
  have he := isolate_int h hd hs hk hD (r:=(∫ x, |D x|)/(16*K)) (by positivity)
  field_simp at he
  rw [pow_succ (16*K) 2,le_div_iff₀ (by positivity),← mul_assoc,
    div_mul_cancel₀ _ (by positivity)] at he
  apply le_of_mul_le_mul_right _ hp
  linarith only [he]

end Planar.V.Cmp
