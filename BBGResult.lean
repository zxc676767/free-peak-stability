import BBGSimple
import BBGSlide
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBG
open Dimension ND NP NJ BAV
variable {n : ℕ} {ε u v t r : ℝ}


theorem inner_value (hn : 1<n) (hε : 0<ε) (hu : ε<u) (v : ℝ) :
    (1-ε/u) * ((u*(v-ε)/(u-ε))^n/(n.factorial:ℝ)) =
      (v-ε)^n * (u/(u-ε))^(n-1)/(n.factorial:ℝ) := by
  have hp := hε.trans hu
  have hl := sub_pos.mpr hu
  have hz : (1-ε/u)*(u/(u-ε))=1 := by field_simp
  rw [←mul_div_assoc,show u*(v-ε)/(u-ε)=(v-ε)*(u/(u-ε)) by ring,mul_pow,
    show (u/(u-ε))^n = (u/(u-ε))^(n-1)*(u/(u-ε)) by
      rw [←pow_succ,Nat.sub_add_cancel (le_of_lt hn)]]
  congr 1
  linear_combination ((v-ε)^n * (u/(u-ε))^(n-1)) * hz

theorem inner_volume (hn : 1<n) (hε : 0<ε) (hu : ε<u) (hv : ε<v) (h : v≤u) :
    volume.real (capPyrOpen n ε u v) =
      (v-ε)^n * (u/(u-ε))^(n-1)/(n.factorial:ℝ) := by
  have hr := div_pos (mul_pos (hε.trans hu) (sub_pos.mpr hv)) (sub_pos.mpr hu)
  rw [slide_set hn hε hu h,slide_volume hn hε hu,simplex_measure _ hr,inner_value hn hε hu]

theorem capPyrOpen_volume (hn : 1<n) (hε : 0<ε) (hu : ε<u) (hv : ε<v) :
    volume.real (capPyrOpen n ε u v) = capPrice n ε u v := by
  unfold capPrice
  rcases le_total v u with h|h
  · rw [inner_volume hn hε hu hv h,min_eq_right h,sub_self,zero_div,add_zero]
  rw [split_volume n hε hu h,inner_volume hn hε hu hu le_rfl,min_eq_left h]

theorem capPyr_finite (n : ℕ) (ε u v : ℝ) : volume (capPyr n ε u v) ≠ ⊤ := by
  have hh : capPyr n ε u v ⊆ simplex n (v+1) :=
    fun _ h => ⟨h.1,h.2.2.1.trans_lt (lt_add_one v)⟩
  exact measure_ne_top_of_subset hh (simplex_finite _ _)

theorem capPrice_cont (n : ℕ) (ε u : ℝ) : Continuous (capPrice n ε u) := by
  unfold capPrice
  fun_prop

theorem capPyr_volume (hn : 1<n) (hε : 0<ε) (hu : ε<u) (hv : ε<v) :
    volume.real (capPyr n ε u v) = capPrice n ε u v := by
  have hh : capPyrOpen n ε u v ⊆ capPyr n ε u v :=
    fun _ h => ⟨h.1,h.2.1,h.2.2.1.le,h.2.2.2⟩
  refine le_antisymm ?_ ((capPyrOpen_volume hn hε hu hv).symm.trans_le
    (measureReal_mono hh (capPyr_finite _ _ _ _)))
  have ht : Tendsto (capPrice n ε u) (𝓝[>] v) (𝓝 (capPrice n ε u v)) :=
    (capPrice_cont n ε u).continuousWithinAt
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hl : v<r := hr
  have hs : capPyr n ε u v ⊆ capPyrOpen n ε u r :=
    fun _ h => ⟨h.1,h.2.1,h.2.2.1.trans_lt hl,h.2.2.2⟩
  rw [←capPyrOpen_volume hn hε hu (hv.trans hl)]
  exact measureReal_mono hs (measure_ne_top_of_subset (capPyrOpen_subset _ _ _ _)
    (simplex_finite _ _))

end Planar.BBG