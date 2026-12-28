import BBZSize
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBZ
open Dimension ND HG BL Ref
variable {n : ℕ} {s y t C a r u v : ℝ} {K P W : Set (Space n)} {x : Space n}
  {f g : Space n → ℝ} {G H : ℕ → Space n → ℝ} {d : ℕ → ℝ}

theorem point (hk : PR.Solid K) (hp : PR.Solid P) (hp₀ : 0∈P)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y • K+d j • P)
    (hH : ∀ᶠ j in atTop, Law s (H j))
    (hy : 0<y)
    (hB : ∀ j, XU.density (G j) (H j) (d j) y ≤ C) :
    Tendsto (fun j => volume.real (adjust s (G j) (H j) y)) atTop (𝓝 (volume.real K)) ∧
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ j in atTop,
      delta K (adjust s (G j) (H j) y) ≤ B*d j := by
  have ht := T_pos s hy
  obtain ⟨B,hB',hh⟩ := size hk hp hp₀ hd hd' ht
  let M₀ := B/(T s y)^n+|C|/XT.w n s y
  have hw := XT.w_pos n s hy
  have hb : ∀ᶠ j in atTop, delta K (adjust s (G j) (H j) y) ≤ M₀*d j := by
    filter_upwards [hG,hH,hh] with j hj hq he
    have hx : IsCompact (HI.slice (H j) (M (G j)) y) :=
      hq.compact_ge (mul_pos hj.1.M_eq.1 (Real.exp_pos _))
    rw [←hj.2 y hy] at he
    have hi := delta_triangle (hk.compact.smul (T s y)) (hj.1.level_compact y) hx
    have h₁ := div_le_div_of_nonneg_right ((hB j).trans (le_abs_self C)) hw.le
    unfold XT.w at h₁
    rw [XU.density_ratio hj.1 hq (hd j) hy] at h₁
    rw [←div_le_iff₀ (hd j),point_delta _ _ (hd j) hy]
    refine (div_le_div_of_nonneg_right hi (mul_pos (hd j) (pow_pos ht n)).le).trans ?_
    rw [add_div]
    refine add_le_add ?_ h₁
    rw [←div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (hd j)).mpr he) (pow_pos ht n).le
  refine ⟨?_,M₀,by unfold M₀; positivity,hb⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hu := hd'.const_mul M₀
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [hG,hH,hb] with j hj hq hw'
  have hc : IsCompact (adjust s (G j) (H j) y) :=
    (hq.compact_ge (mul_pos hj.1.M_eq.1 (Real.exp_pos _))).smul _
  rw [Real.dist_eq,abs_sub_comm]
  exact (QD.volume_delta hk.compact hc).trans hw'

end Planar.BBZ

