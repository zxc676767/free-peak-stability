import JSLoss
import JSWeighted

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem flat_small (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hr : 0<r) :
    ∃ b > 0, ∀ c ∈ Icc 0 b, 0≤V.loss n s c ∧ V.loss n s c ≤ r ∧
      (V.coeff n s/2)*c^(n+1) ≤ V.gap n s c := by
  have hh := V.flat_limit hn hs
  have he := ((hh.1.eventually (eventually_lt_nhds
    (show (1:ℝ)<2 by norm_num))).and (hh.2.1.eventually
      (eventually_gt_nhds (half_lt_self (V.coeff_pos hn hs))))).and
        (mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds (half_pos hr)))
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨b/2,half_pos hb,?_⟩
  intro c hc
  rcases hc.1.eq_or_lt with h|h
  · rw [← h,V.gap_zero hs,V.loss,V.high_zero,ref_avg hs,sub_self,
      zero_pow (Nat.succ_ne_zero _),mul_zero]
    exact ⟨le_rfl,hr.le,le_rfl⟩
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hb' (show c ∈ Ioo 0 b from ⟨h,hc.2.trans_lt (half_lt_self hb)⟩)
  refine ⟨(sub_pos.mpr (high_range hn hs h).2).le,?_,
    ((lt_div_iff₀ (pow_pos h _)).mp h₂).le⟩
  have ht : c < r/2 := h₃
  linarith only [(div_lt_iff₀ h).mp h₁,ht]

theorem coefficient (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (h : Roots n s u v) {A : ℝ} (hA : 0<A)
    (hW : ∀ {F G}, Cross s u v F G → weight n F G ≤ A*delta n u v F G) :
    ∃ b > 0, ∀ {F G k c}, Cross s u v F G → moment n F 0=1 →
       G=(fun y => k*BP.high s c y) → 0<k → c ∈ Icc 0 b →
       delta n u v F G/2+moment n G 0*((V.coeff n s/2)*c^(n+1)) ≤ sigma2 n s-BP.var n F := by
  have hm := (V.coeff_aux hs).1
  let R := 1/2 / ((2*(Center.mu n s+2)+1)*A)
  have hp : 0<R := by dsimp [R];positivity
  have hr : (2*(Center.mu n s+2)+1)*R*A ≤ 1/2 := by
    dsimp [R]
    exact le_of_eq (by field_simp;ring)
  obtain ⟨b,hb,hb'⟩ := flat_small hn hs (lt_min hp one_pos)
  refine ⟨b,hb,?_⟩
  intro F G k c H h₀ hG hk hc
  obtain ⟨hd,hd',hg⟩ := hb' c hc
  have hl : Center.mu n s-avg n G=V.loss n s c := by rw [hG,avg_scale n _ hk];rfl
  have ht : sigma2 n s-BP.var n G=V.gap n s c := by rw [hG,var_scale n _ hk];rfl
  have hZ := moment_small hs H.first H.second (by norm_num : 0≤1)
  rw [h₀] at hZ
  have hD := loss_diff hs H.first H.second h₀
  rw [hl] at hD
  have hid := identity hs h H h₀
  rw [hl,ht] at hid
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (mass_pos H.second hs).le)).trans
    (absorb ((abs_nonneg _).trans hZ) hd (le_min_iff.mp hd').2 hm
      (delta_nn n u v F G) hp (hW H) hid hZ hD hr (le_min_iff.mp hd').1)

end Planar.JS
