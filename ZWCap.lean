import JSSecant

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Planar.ZW
open Dimension ND Ref JS
variable {n : ℕ} {s u v : ℝ} {f : Space n → ℝ}

/-- Approach the peak through positive levels. This argument requires no
continuity of the level profile at zero. -/
theorem peak_secant (hn : 0<n) (hf : Law s f)
    (hc : Cross s u v (profile s f) (secant s u v f)) :
    M f * volume.real (level f 0) ≤ (slopeF s u v f*offsetF s u v f)^n := by
  have ht := (((T_continuous s).tendsto 0).add_const (offsetF s u v f)).const_mul (slopeF s u v f)
  rw [T_zero,zero_add] at ht
  refine ge_of_tendsto ((ht.pow n).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hc.left)] with y hy h₁
  have hi : level f 0 ⊆ level f y := by
    intro x hx
    obtain ⟨hp,hz⟩ := hf.level_iff.mp hx
    exact hf.level_iff.mpr ⟨hp,hz.trans (le_of_lt hy)⟩
  have hv := measureReal_mono (μ:=volume) hi (hf.level_compact y).measure_lt_top.ne
  exact (mul_le_mul_of_nonneg_left hv hf.M_eq.1.le).trans
    ((profile_pow hf hn y).symm.trans_le
      (pow_le_pow_left₀ (hc.first.pos y hy).le (hc.below hy h₁) n))

/-- A uniform power bound for the probability mass of the top plateau. -/
theorem cap (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ C>0, ∀ᶠ f in JS.near n s,
      (M f * volume.real (level f 0))^(n+1) ≤ C * (V.errorV s f)^n := by
  obtain ⟨u,v,h⟩ := roots_exist hn hs
  obtain ⟨_,_,hb⟩ := near_bound hn hs h
  have hp := target_pos hs
  have hv := V.coeff_pos hn hs
  let A := target n s+1
  have ha : 0<A := by unfold A;positivity
  refine ⟨(A^(n+1)*(4/V.coeff n s))^n,by positivity,?_⟩
  filter_upwards [near_data n s,near_cross hn hs h,hb,
    (slope_limit hn hs h).eventually_lt_const (lt_add_one _)] with f hf hc he hk
  have h₁ := peak_secant hn hf.1 hc.2.2
  refine (pow_le_pow_left₀ (mul_nonneg hf.1.M_eq.1.le measureReal_nonneg) h₁ (n+1)).trans ?_
  rw [←pow_mul,Nat.mul_comm,pow_mul,mul_pow,←mul_pow _ (V.errorV s f),mul_assoc (A^(n+1))]
  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hc.1.le _) (pow_nonneg hc.2.1 _))
    (mul_le_mul (pow_le_pow_left₀ hc.1.le hk.le _) he.2.2.2 (pow_nonneg hc.2.1 _)
      (pow_nonneg ha.le _)) _

end Planar.ZW
