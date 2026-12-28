import NQProbe

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NQ
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}
variable {F G : ℝ → ℝ} {l d k : ℝ}

theorem local_model (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∃ R>0, ∃ A>0, ∀ ⦃f : Space n → ℝ⦄, Law s f →
      Cross s u v (profile s f) (secant s u v f) →
      ∀ ⦃r : ℝ⦄, 0<r → r≤R → ∀ x, |x-u|≤r ∨ |x-v|≤r →
      gap s u v f x ≤ A*r*mismatch s u v f := by
  have hu := h.lo
  have hv := h.hi
  let a := u/2
  let b := v+1
  have ha : 0<a := half_pos hu
  have hau : a<u := half_lt_self hu
  have hvb : v<b := lt_add_one _
  have hab := hau.trans (hv.trans hvb)
  let R := min ((u-a)/2) (min ((b-v)/2) (v-u))
  have hR : 0<R := lt_min (half_pos (sub_pos.mpr hau))
    (lt_min (half_pos (sub_pos.mpr hvb)) (sub_pos.mpr hv))
  let d := min (T s u-T s a) (T s b-T s v)
  have hd : 0<d := lt_min (sub_pos.mpr (T_strict s hau)) (sub_pos.mpr (T_strict s hvb))
  obtain ⟨M,hM,hM'⟩ := JS.compact hn hs ha hau.le hv hvb.le
  let D := Real.exp (|s| *b)
  have hD : 0<D := Real.exp_pos _
  let k := T s b/T s (a/2)
  have hk : 0<k := div_pos (T_pos _ (ha.trans hab)) (T_pos _ (half_pos ha))
  let A := (n:ℝ)*(D/d)*k^(n-1)*M
  refine ⟨R,hR,A,by unfold A;positivity,?_⟩
  intro f hf H r hr hr' x hx
  obtain ⟨h₀,h₁,h₂⟩ := (show r≤(u-a)/2 ∧ r≤(b-v)/2 ∧ r≤v-u from by
    simpa [R] using hr')
  have hax : a<x := by rcases hx with h|h <;> linarith only [h₀,abs_le.mp h,hau,hv]
  have hxb : x<b := by
    have hrb := h₁.trans_lt (half_lt_self (sub_pos.mpr hvb))
    rcases hx with h|h
    · exact sub_lt_sub_iff_right v |>.mp
        ((sub_le_sub_left hv.le x).trans_lt (((abs_le.mp h).2).trans_lt hrb))
    exact sub_lt_sub_iff_right v |>.mp (((abs_le.mp h).2).trans_lt hrb)
  have hx' : x∈Icc a b := ⟨hax.le,hxb.le⟩
  have hp := ha.trans hax
  let F := profile s f
  let G := secant s u v f
  have edge : ∃ z∈Icc a b, d * |F x-G x| ≤ D*r * |F z-G z| := by
    rcases hx with hx|hx
    · refine ⟨a,left_mem_Icc.mpr hab.le,?_⟩
      have hu' : u∈Icc a b := ⟨hau.le,(hv.trans hvb).le⟩
      have h₂' : x≤v := by linarith only [abs_le.mp hx,h₂]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans
        ((low_edge H ha hau hax h₂').trans (mul_le_mul_of_nonneg_right
          ((T_bound s ha hu' hx').trans (mul_le_mul_of_nonneg_left hx hD.le)) (abs_nonneg _)))
    refine ⟨b,right_mem_Icc.mpr hab.le,?_⟩
    have hv' : v∈Icc a b := ⟨(hau.trans hv).le,hvb.le⟩
    have h₂' : u≤x := by linarith only [abs_le.mp hx,h₂]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans
      ((high_edge H hvb hxb h₂').trans (mul_le_mul_of_nonneg_right
        ((T_bound s ha hv' hx').trans (mul_le_mul_of_nonneg_left hx hD.le)) (abs_nonneg _)))
  obtain ⟨z,hz,he⟩ := edge
  have he' : |F x-G x| ≤ (D*r/d)*|F z-G z| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ d]
    exact he
  have hl := half_lt_self ha
  have hP := H.power hn (half_pos ha) (hl.trans hab) hvb.le hp hxb.le (hl.trans_le hz.1)
    (div_pos (mul_pos hD hr) hd) he'
  have hQ := (le_add_of_nonneg_right (abs_nonneg _)).trans_eq (split_abs hn hs h hf H hp)
  change gap s u v f x ≤ |JS.diff n F G x| at hQ
  rw [JS.diff,abs_mul,abs_of_pos (Real.exp_pos _)] at hQ
  refine hQ.trans ((mul_le_of_le_one_left (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.le))).trans ?_)
  have hZ := hM' H z hz
  refine hP.trans ((mul_le_mul_of_nonneg_left hZ (by
    change 0≤(n:ℝ)*(D*r/d)*k^(n-1)
    positivity)).trans_eq ?_)
  unfold A k mismatch
  ring

end Planar.NQ
