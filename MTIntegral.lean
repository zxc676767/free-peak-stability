import MTCommon

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}

theorem System.restrict (h : System I n w η k) (hi : i ≤ k) : System I n w η i :=
  ⟨h.dom,h.dim,h.wc,h.wp,h.unit,fun j hj => h.cont j (hj.trans hi),
    fun j hj => h.int j (hj.trans hi), fun j hj => h.cheb j (hj.trans hi)⟩

theorem System.mom_int (h : System I n w η k) (hi : i ≤ k) (hr : Adm I R) :
    IntegrableOn (fun t => η i t * R t ^ n * w t) I := by
  obtain ⟨C,hc,hb⟩ := hr.bound h.dom
  have hm := ((h.cont i hi).mul ((hr.cont h.dom).pow n)).mul h.wc
  refine ((h.int i hi).const_mul (C^n)).mono'
    (hm.aestronglyMeasurable h.dom.isOpen.measurableSet) ?_
  filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (hr.nn _ ht) n),
    abs_of_pos (h.wp _ ht)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hr.nn _ ht) (hb _ ht) n) (abs_nonneg _)) (h.wp _ ht).le).trans_eq ?_
  rw [mul_pow];ring

theorem Adm.pos (hr : Adm I R) (h : System I n w η k)
    (hm : mom I n w (η 0) R = 1) (x : ℝ) (hx : x ∈ I) : 0 < R x := by
  by_contra! hl
  have he : ∀ t ∈ I, R t = 0 := by
    intro t ht
    refine le_antisymm ?_ (hr.nn t ht)
    rcases le_or_gt t x with ht'|ht'
    · exact (hr.mono ht hx ht').trans hl
    apply nonpos_of_mul_nonpos_right _ (h.dom.pos _ hx)
    exact (hr.ratio h.dom hx ht ht').trans (mul_nonpos_of_nonneg_of_nonpos (h.dom.pos _ ht).le hl)
  have hz : mom I n w (η 0) R = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
    simp [he t ht,zero_pow h.dim.ne']
  exact one_ne_zero (hm.symm.trans hz)

end Planar.MT
