import MTWeight
import MEOrder
import MTConstrained
import BPProfile

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


open BP Ref Dimension ND
variable {s : ℝ} {q : ℕ → ℝ} {f g : Space n → ℝ}

structure Orders (n : ℕ) (s : ℝ) (q : ℕ → ℝ) (k : ℕ) : Prop where
  distinct : InjOn q (Iio k)
  good : ∀ i < k, max 0 (-(n:ℝ)*s) < q i

abbrev value (n : ℕ) (s : ℝ) (q : ℕ → ℝ) (i : ℕ) :=
  mom (interval s) n (weight s) (orderTest s q i)

theorem order_pos (i : ℕ) (ht : x ∈ interval s) : 0 < orderTest s q i x := by
  cases i with
  | zero => exact one_pos
  | succ i =>
    rw [orderTest]
    split
    · exact time_pos ht
    exact Real.exp_pos _

theorem system (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hq : Orders n s q k) :
    System (interval s) n (weight s) (orderTest s q) k := by
  have h := model hn hs
  refine ⟨h.dom,hn,h.wc,h.wp,fun _ _ => rfl,?_,?_,order_cheb s hq.distinct⟩
  · intro i _
    cases i with
    | zero => exact continuousOn_const
    | succ i =>
      change ContinuousOn (fun t => if q i = 1 then time s t else Real.exp ((1-q i)*time s t)) _
      by_cases e : q i = 1
      · simp only [if_pos e];exact time_cont s
      simp only [if_neg e]
      exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (time_cont s))
  intro i hi
  cases i with
  | zero => simpa only [orderTest,abs_one,mul_one] using h.wi
  | succ i =>
    by_cases e : q i = 1
    · apply h.li.integrable.congr
      filter_upwards [ae_restrict_mem (interval_meas s)] with t ht
      rw [abs_of_pos (order_pos _ ht),orderTest,if_pos e,mul_comm (time s t)]
    rw [weighted_int (fun t => (1+t)^n * |orderTest s q (i+1) t|)]
    apply (HR.envelope_int hn hs (hq.good i hi)).integrable.congr
    filter_upwards with y
    rw [orderTest,if_neg e,time_T,abs_of_pos (Real.exp_pos _),mul_assoc,← Real.exp_add]
    ring_nf

theorem value_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hq : Orders n s q k)
    (hr : Adm (interval s) R) (hm : value n s q 0 R = 1) (hi : i ≤ k) :
    0 < value n s q i R := by
  have h := system hn hs hq
  have e : ∀ t ∈ interval s, 0 < orderTest s q i t * R t ^ n * weight s t := by
    intro t ht
    exact mul_pos (mul_pos (order_pos i ht) (pow_pos (hr.pos h hm _ ht) _)) (h.wp _ ht)
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ (h.mom_int hi hr)).mpr
  · exact (h.dom.isOpen.measure_pos volume h.dom.nonempty).trans_le
      (measure_mono fun t ht => ⟨(e _ ht).ne',ht⟩)
  · filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
    exact (e _ ht).le

theorem value_mass (n : ℕ) (s : ℝ) (q : ℕ → ℝ) (R : ℝ → ℝ) :
    value n s q 0 R = ∫ y in Ioi (0:ℝ), pR n s R y := by
  unfold value mom
  rw [weighted (fun t => orderTest s q 0 t * R t^n)]
  simp only [orderTest,one_mul,pR,mul_comm]

end Planar.MT
