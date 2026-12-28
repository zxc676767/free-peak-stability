import BDNResult
import BBXBase
import ICWClosed
import ICXWeight
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEO
open Dimension NP NJ OP OQ
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}

def field (K A : Set (Space n)) (ω : Dir n) := supVal A (nu K 0 ω)
def speed (K A B : Set (Space n)) (ω : Dir n) := field K B ω - field K A ω

def fee (n : ℕ) (s c : ℝ) (P : Prop) (r : ℝ) :=
  if P then BBX.contact n s c r else BBX.ordinary n s c r

def fit (s c : ℝ) (K : Set (Space n)) (F : Dir n → ℝ) (C : Set (Dir n))
    (b : ℝ) (x : Space n) :=
  ∫ ω, fee n s c (ω∈C) (YJ.residual K F b x ω) ∂σ n

def value (s c : ℝ) (K : Set (Space n)) (F : Dir n → ℝ) (C : Set (Dir n)) :=
  ⨅ b, ⨅ x, fit s c K F C b x

def low (n : ℕ) (s c : ℝ) := min (YH.price n s (-c)) (YH.price n s c)
def cap (n : ℕ) (s c : ℝ) := YH.price n s (-c)+ICZ.priceStar n s c

theorem prices (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    0<low n s c ∧ low n s c ≤ cap n s c := by
  have hp := YH.price_pos (by omega) hs (YJ.flip hc)
  have hq := YH.price_pos (by omega) hs hc
  have hz := IDE.premium hn hs hc
  exact ⟨lt_min hp hq,(min_le_left ..).trans (le_add_of_nonneg_right (hq.trans hz).le)⟩

theorem pospart (x y : ℝ) : |max x 0-max y 0| ≤ |x-y| := by
  rcases le_total 0 x with h|h <;> rcases le_total 0 y with k|k
  · rw [max_eq_left h,max_eq_left k]
  · rw [max_eq_left h,max_eq_right k,sub_zero,abs_of_nonneg h]
    exact ((le_sub_self_iff _).mpr k).trans (le_abs_self _)
  · rw [max_eq_right h,max_eq_left k,zero_sub,abs_neg,abs_of_nonneg k,abs_sub_comm]
    exact ((le_sub_self_iff _).mpr h).trans (le_abs_self _)
  rw [max_eq_right h,max_eq_right k,sub_self,abs_zero]
  exact abs_nonneg _

theorem fee_lower (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (P : Prop) (x : ℝ) : |x| * low n s c ≤ fee n s c P x := by
  have hp := min_le_left (YH.price n s (-c)) (YH.price n s c)
  have hq := min_le_right (YH.price n s (-c)) (YH.price n s c)
  have hz := hq.trans (IDE.premium hn hs hc).le
  rw [show |x|=max x 0+max (-x) 0 by
    rcases le_total 0 x with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h,add_zero]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h,zero_add],add_mul]
  unfold fee
  split
  · exact add_le_add (mul_le_mul_of_nonneg_left hp (le_max_right _ _))
      (mul_le_mul_of_nonneg_left hz (le_max_right _ _))
  exact add_le_add (mul_le_mul_of_nonneg_left hp (le_max_right _ _))
    (mul_le_mul_of_nonneg_left hq (le_max_right _ _))

theorem fee_lip (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (P : Prop) (x y : ℝ) : |fee n s c P x-fee n s c P y| ≤ |x-y| * cap n s c := by
  have hp := YH.price_pos (by omega) hs (YJ.flip hc)
  have hq := YH.price_pos (by omega) hs hc
  have hz := IDE.premium hn hs hc
  have h (v : ℝ) (hv : 0<v) (hu : v≤ICZ.priceStar n s c) :
      |(max x 0 * YH.price n s (-c)+max (-x) 0 * v) -
       (max y 0 * YH.price n s (-c)+max (-y) 0 * v)| ≤ |x-y| * cap n s c := by
    rw [add_sub_add_comm,←sub_mul,←sub_mul,cap,mul_add]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hv]
    have he := pospart (-x) (-y)
    rw [neg_sub_neg,abs_sub_comm y] at he
    exact add_le_add (mul_le_mul_of_nonneg_right (pospart _ _) hp.le)
      (mul_le_mul he hu hv.le (abs_nonneg _))
  unfold fee
  split
  · exact h _ (hq.trans hz) le_rfl
  exact h _ hq hz.le

theorem fee_bound (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (P : Prop) (x : ℝ) : |fee n s c P x| ≤ |x| * cap n s c := by
  have he : fee n s c P 0=0 := by simp [fee,BBX.contact,BBX.ordinary]
  simpa only [he,sub_zero] using fee_lip hn hs hc P x 0

end Planar.BEO
