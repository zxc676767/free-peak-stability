import MVBase

/-! Polynomial integration with signed directions of at most linear
growth. The weight loses exactly one available factor per step. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.MT.Var
variable {I : Set ℝ} {R S W : ℝ → ℝ} {n k : ℕ}

structure LinearGrowth (I : Set ℝ) (R : ℝ → ℝ) : Prop where
  cont : ContinuousOn R I
  bound : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ I, |R t| ≤ C * (1+t)

structure Weight (I : Set ℝ) (n : ℕ) (W : ℝ → ℝ) : Prop where
  cont : ContinuousOn W I
  int : IntegrableOn (fun t => W t * (1+t)^n) I

theorem weight_test {w : ℝ → ℝ} {η : ℕ → ℝ → ℝ} (h : System I n w η k)
    (i : Fin (k+1)) : Weight I n (fun t => η i t * w t) := by
  refine ⟨(h.cont _ (Nat.le_of_lt_succ i.isLt)).mul h.wc,?_⟩
  apply (h.int _ (Nat.le_of_lt_succ i.isLt)).integrable.mono'
    (((h.cont _ (Nat.le_of_lt_succ i.isLt)).mul h.wc).mul
      ((continuousOn_const.add continuousOn_id).pow n) |>.aestronglyMeasurable
        h.dom.isOpen.measurableSet)
  filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
  rw [id_eq,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (h.wp _ ht),
    abs_of_pos (pow_pos (add_pos one_pos (h.dom.pos _ ht)) n)]
  exact le_of_eq (by ring)

theorem Weight.drop (hd : Dom I) (h : Weight I (n+1) W) (hr : LinearGrowth I R) :
    Weight I n (fun t => W t * R t) := by
  obtain ⟨C,hC,he⟩ := hr.bound
  refine ⟨h.cont.mul hr.cont,?_⟩
  apply (h.int.integrable.norm.const_mul C).mono'
    (((h.cont.mul hr.cont).mul ((continuousOn_const.add continuousOn_id).pow n)).aestronglyMeasurable hd.isOpen.measurableSet)
  filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with t ht
  simp only [id_eq,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (add_pos one_pos (hd.pos _ ht))]
  calc
    _ ≤ |W t| * (C * (1+t)) * (1+t)^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he _ ht) (abs_nonneg _))
        (pow_nonneg (add_pos one_pos (hd.pos _ ht)).le _)
    _ = _ := by rw [pow_succ]; ring

theorem Weight.power (hd : Dom I) (h : Weight I n W) (hr : LinearGrowth I R) :
    IntegrableOn (fun t => W t * R t ^ n) I := by
  induction n generalizing W with
  | zero => simpa only [pow_zero] using h.int
  | succ n ih =>
    apply (ih (h.drop hd hr)).integrable.congr
    filter_upwards with t
    rw [pow_succ]
    ring

end Planar.MT.Var
