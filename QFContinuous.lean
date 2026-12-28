import QFWidth

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.QF
open BP HD
variable {n : ℕ} {a b β M : ℝ}


theorem G_cont (j : ℕ) : ContinuousOn (HD.G j) (Ioi 0) := by
  have h := (intervalIntegral.continuous_primitive (μ:=volume) ((w_cont j).intervalIntegrable) (0:ℝ)).continuousOn
      (s:=Ioi (0:ℝ))
  apply h.congr
  intro a ha
  exact (intervalIntegral.integral_of_le (show 0 ≤ a from le_of_lt ha) (f:=w j)).symm

theorem var_cont (hn : 0 < n) :
    ContinuousOn (fun a => BP.var n (BP.low 0 a)) (Ioi 0) := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    have h : ∀ a ∈ Ioi (0:ℝ), HD.G n a ≠ 0 := fun _ h => (G_pos n h).ne'
    exact (((G_cont (n+2)).div (G_cont n) h).sub
      (((G_cont (n+1)).div (G_cont n) h).pow 2)).congr fun a ha => (lower_law n ha).2

theorem lower_variance (hn : 0 < n) (hβ : 0 < β) :
    BP.var n (BP.low 0 β) ≤ β*n := by
  rw [(low_formula hn hβ).2]
  have hm := width_nonneg hn hβ
  have h := mul_nonneg hm (dropMean_pos hn hβ).le
  unfold width dropMean at h
  unfold width at hm
  exact (show avg n (BP.low 0 β) - _ ≤ β by linarith only [h,hm]).trans
    (le_mul_of_one_le_right hβ.le (by exact_mod_cast hn))

theorem vary (hn : 0 < n) (hβ : 0 < β) (ha : β ≤ a)
    (hv : β*n ≤ BP.var n (BP.low 0 a)) :
    ∃ c ∈ Icc β a, BP.var n (BP.low 0 c) = β*n :=
  intermediate_value_Icc ha ((var_cont hn).mono (fun _ h => hβ.trans_le h.1))
    ⟨lower_variance hn hβ,hv⟩

end Planar.QF
