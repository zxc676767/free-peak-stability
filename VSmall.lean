import VLimits
import VTriangle
import VBarrier

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε : ℝ} {f : Space n → ℝ}


theorem tv_small {t u v L C η : ℝ} (_hn : 0 < n) (hc : 0 < C) (_hL : 0 < L)
    (hu : 0 ≤ u) (hv : 0 < v) (huv : u ≤ L * root n v)
    (ht : t^3 ≤ C * u^2 * v) (he : C * L^2 * (root n v)^n ≤ η^3) :
    t ≤ η * root n v := by
  have hr := root_pos n hv
  have h3 : t^3 ≤ (η * root n v)^3 := by
    calc
      t^3 ≤ C * (L * root n v)^2 * v := ht.trans (by gcongr)
      _ = (C * L^2 * (root n v)^n) * (root n v)^3 := by
        conv_lhs => rhs; rw [← root_pow n hv.le,pow_succ]
        ring
      _ ≤ _ := by rw [mul_pow η]; exact mul_le_mul_of_nonneg_right he (by positivity)
  exact (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp h3

theorem near_estimate (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : FlatScale n s) (hcmp : Compare n s) {b : ℝ} (hb : constant n s < b) :
    ∃ δ > 0, ∀ f : Space n → ℝ, Law s f → 0 < errorV s f → errorV s f < δ →
      TD.dist s f ≤ b * root n (errorV s f) := by
  obtain ⟨C,hC,htv⟩ := hcmp
  obtain ⟨hl,hd⟩ := normalized hn hs h
  let L := 1/root n (coeff n s) + 1
  have hL : 0 < L := add_pos (one_div_pos.mpr (root_pos n (coeff_pos hn hs))) one_pos
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have he := (hl.eventually (eventually_lt_nhds (show 1/root n (coeff n s) < L from
    lt_add_one _))).and (hd.eventually (eventually_lt_nhds ha))
  obtain ⟨c,hc,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨δ,hδ,hm⟩ := local_match hn hs hc
  have hv : Tendsto (fun v => C * L^2 * (root n v)^n) (𝓝[>] 0) (𝓝 0) := by
    have e := (((root_cont n).tendsto 0).pow n).const_mul (C*L^2)
    rw [root_zero,zero_pow hn.ne',mul_zero] at e
    exact e.mono_left nhdsWithin_le_nhds
  obtain ⟨w,hw,hw'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hv.eventually (eventually_lt_nhds (pow_pos (sub_pos.mpr hab) 3)))
  refine ⟨min δ w,lt_min hδ hw,?_⟩
  intro f hf hp hh
  obtain ⟨t,ht,heq,hg⟩ := hm f hf hp (lt_min_iff.mp hh).1
  have hgp := gap_pos hn hs ht.1
  have hrl := root_mono n hgp.le hg
  have hs₁ : loss n s t / root n (gap n s t) < L ∧
      dist n s t / root n (gap n s t) < a := hsmall ht
  have hl' := ((div_lt_iff₀ (root_pos n hgp)).mp hs₁.1).le.trans
    (mul_le_mul_of_nonneg_left hrl hL.le)
  have ha' := (constant_pos hn hs).trans ha
  have hd' := ((div_lt_iff₀ (root_pos n hgp)).mp hs₁.2).le.trans
    (mul_le_mul_of_nonneg_left hrl ha'.le)
  have htv' := (htv f t hf ht.1 heq).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ hgp.le) (by positivity))
  have he' : C * L^2 * (root n (errorV s f))^n < (b-a)^3 :=
    hw' ⟨hp,(lt_min_iff.mp hh).2⟩
  have ht' := tv_small hn hC hL (sub_nonneg.mpr (high_range hn hs ht.1).2.le)
    hp hl' htv' he'.le
  exact (model_triangle hf hn hs ht.1.le).trans ((add_le_add ht' hd').trans_eq (by ring))

end Planar.V
