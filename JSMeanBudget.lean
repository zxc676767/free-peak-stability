import JSMean
import JSNonflat

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem mean_proxy (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    (fun f => V.coeff n s*(TS.deficit n s f)^(n+1)-V.coeff n s*proxy s u v f^(n+1))
      =o[near n s] (V.errorV s) := by
  obtain ⟨A,hA,hA'⟩ := near_bound hn hs h
  have hm := (V.coeff_aux hs).1
  have hv := V.coeff_pos hn hs
  have hp : Tendsto (proxy s u v) (near n s) (𝓝 0) := by
    simpa only [mul_zero] using (mass_limit hn hs h).mul (gloss_limit hn hs h)
  have ht := (((hp.add (deficit_limit hn hs)).pow n).const_mul
    (V.coeff n s*((n:ℝ)+1)*((Center.mu n s+2)*A)))
  rw [zero_add,zero_pow hn.ne',mul_zero] at ht
  obtain ⟨b,hb,hb'⟩ := flat_small hn hs one_pos
  refine isLittleO_iff.mpr ?_
  intro ε hε
  filter_upwards [hA',near_data n s,near_cross hn hs h,
    (offset_limit hn hs h).eventually (eventually_lt_nhds hb),
    ht.eventually (eventually_lt_nhds hε)] with f ha hf hc hz he
  have ht' : V.coeff n s*((n:ℝ)+1)*((Center.mu n s+2)*A)*
      (proxy s u v f+TS.deficit n s f)^n < ε := he
  have hl : 0≤proxy s u v f :=
    mul_nonneg (mass_pos hc.2.2.second hs).le (hb' _ ⟨hc.2.1,hz.le⟩).1
  have hd : 0≤TS.deficit n s f := sub_nonneg.mpr (hf.1.moments hn hs).2.2
  have hw : |proxy s u v f-TS.deficit n s f| ≤ (Center.mu n s+2)*(A*V.errorV s f) :=
    (secant_identity hn hs h hf.1 hc.1).2.trans (mul_le_mul_of_nonneg_left ha.2.1 (by positivity))
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hf.2.le,abs_sub_comm,← mul_sub,abs_mul,abs_of_pos hv]
  have hu := power_up n hl hd (le_add_of_nonneg_right hd) (le_add_of_nonneg_left hl)
  refine (mul_le_mul_of_nonneg_left hu hv.le).trans ?_
  have he' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ)≤n+1))
      (pow_nonneg (add_nonneg hl hd) n)) hv.le
  refine he'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right ht'.le hf.2.le))
  exact le_of_eq (by ring)

/-- Intrinsic version of the secant decomposition. The second term
uses the mean deficit of the original density. -/
theorem mean_budget (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    (fun f => mismatch s u v f+V.coeff n s*(TS.deficit n s f)^(n+1)-V.errorV s f)
      =o[near n s] (V.errorV s) := by
  apply (((budget hn hs h).add (proxy_offset hn hs h)).add (mean_proxy hn hs h)).congr_left
  intro f
  ring

end Planar.JS
