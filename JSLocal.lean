import JSSecant

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem near_compact (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (ha : 0<a) (b : ℝ) :
    ∃ B > 0, ∀ᶠ f in near n s, ∀ x ∈ Icc a b,
      |M f*volume.real (level f x)-secant s u v f x^n| ≤ B*V.errorV s f := by
  obtain ⟨C,hC,hC'⟩ := compact hn hs (lt_min ha h.lo) (min_le_right _ _) h.hi
    (le_max_right b v)
  obtain ⟨A,_,hA⟩ := near_bound hn hs h
  refine ⟨C*2,by positivity,?_⟩
  filter_upwards [near_data n s,near_cross hn hs h,hA] with f hf hc hW
  intro x hx
  rw [← profile_pow hf.1 hn,abs_sub_comm]
  exact (hC' hc.2.2 x ⟨(min_le_left _ _).trans hx.1,hx.2.trans (le_max_left _ _)⟩).trans
    ((mul_le_mul_of_nonneg_left hW.1 hC.le).trans_eq (mul_assoc _ _ _).symm)

theorem near_floor (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (ha : 0<a) :
    ∃ L > 0, ∀ᶠ f in near n s, ∀ x ≥ a, L ≤ secant s u v f x := by
  have hp := half_pos (target_pos hs)
  refine ⟨_,mul_pos hp (T_pos s ha),?_⟩
  filter_upwards [near_cross hn hs h,(slope_limit hn hs h).eventually
    (eventually_gt_nhds (half_lt_self (target_pos hs)))] with f hc hk
  intro x hx
  exact mul_le_mul (le_of_lt hk) (((T_strict s).monotone hx).trans
    (le_add_of_nonneg_right hc.2.1)) (T_pos s ha).le hc.1.le

theorem near_radius (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (ha : 0<a) (b : ℝ) :
    ∃ B > 0, ∀ᶠ f in near n s, ∀ x ∈ Icc a b,
      |profile s f x-secant s u v f x| ≤ B*V.errorV s f := by
  obtain ⟨B,hB,hB'⟩ := near_compact hn hs h ha b
  obtain ⟨L,hL,hL'⟩ := near_floor hn hs h ha
  refine ⟨B/L^(n-1),by positivity,?_⟩
  filter_upwards [near_data n s,near_cross hn hs h,hB',hL'] with f hf hc hb hl
  intro x hx
  have he := hb x hx
  rw [← profile_pow hf.1 hn,abs_sub_comm] at he
  have hv := hl x hx.1
  have ht := (hc.2.2.first.pos x (ha.trans_le hx.1)).le
  rw [abs_sub_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0<L^(n-1))]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hv _) (abs_nonneg _)).trans ?_
  have hw := power_down (n-1) (hL.le.trans hv) ht
  rw [Nat.sub_add_cancel hn] at hw
  exact hw.trans he

theorem near_relative (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (ha : 0<a) (b : ℝ) :
    ∃ B > 0, ∀ᶠ f in near n s, ∀ x ∈ Icc a b,
      |M f*volume.real (level f x)/secant s u v f x^n-1| ≤ B*V.errorV s f := by
  obtain ⟨B,hB,hB'⟩ := near_compact hn hs h ha b
  obtain ⟨L,hL,hL'⟩ := near_floor hn hs h ha
  refine ⟨B/L^n,by positivity,?_⟩
  filter_upwards [near_data n s,hB',hL'] with f hf hb hl
  intro x hx
  have hv := hl x hx.1
  have hp := pow_pos (hL.trans_le hv) n
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (hb x hx) hp.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hB.le hf.2.le) (pow_pos hL _) (pow_le_pow_left₀ hL.le hv n))

end Planar.JS
