import BBZShape
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBZ
open Dimension ND HG BL Ref
variable {n : ℕ} {s y t C a r u v : ℝ} {K P W : Set (Space n)} {x : Space n}
  {f g : Space n → ℝ} {G H : ℕ → Space n → ℝ} {d : ℕ → ℝ}


theorem select (hd : ∀ j, 0<d j)
    (hG : ∀ᶠ j in atTop, Law s (G j))
    (hH : ∀ᶠ j in atTop, Law s (H j))
    (ha : 0<a) (hm : Tendsto (fun j => M (G j)) atTop (𝓝 a))
    (htv : ∀ᶠ j in atTop, BL.tv (G j) (H j) ≤ C*d j) :
    ∃ y t B : ℝ, 0<y ∧ y<t ∧ ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ j, XU.density (G (p j)) (H (p j)) (d (p j)) y ≤ B ∧
        XU.density (G (p j)) (H (p j)) (d (p j)) t ≤ B := by
  let f := fun j => XU.density (G j) (H j) (d j)
  have hi : ∀ᶠ j in atTop, Integrable (f j) := (hG.and hH).mono fun j hj =>
    XU.density_int hj.1 hj.2 _
  have hn : ∀ᶠ j in atTop, ∀ y, 0≤f j y :=
    hG.mono fun j hj => XU.density_nonneg hj (hd j) _
  have hb : ∀ᶠ j in atTop, (∫ y, f j y) ≤ 4*|C|/a := by
    filter_upwards [hG,hH,htv,hm.eventually_const_lt (half_lt_self ha)] with j hj hq ht hp'
    have hd₀ := hd j
    have hv := hj.M_eq.1
    unfold f XU.density
    rw [integral_div,(HI.height_tv hv hj hq).2,div_le_div_iff₀ (mul_pos hv hd₀) ha]
    have hc := ht.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hd₀.le)
    linarith only [mul_le_mul_of_nonneg_right hc ha.le,
      mul_le_mul_of_nonneg_right hp'.le (mul_nonneg (abs_nonneg C) hd₀.le)]
  obtain ⟨y,t,hy,ht,p,hs',hj⟩ := YL.two hi hn hb
  exact ⟨y,t,_,hy,ht,p,hs',hj⟩

end Planar.BBZ


