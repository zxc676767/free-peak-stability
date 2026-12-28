import ZZFPrice
import XTFatou
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YL
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s y t C : ℝ} {Y : Set (Space (m+2))}
  {G g : ℕ → Space (m+2) → ℝ} {d l : ℕ → ℝ} {E : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

theorem height {f : ℕ → ℝ → ℝ} (hi : ∀ᶠ j in atTop, Integrable (f j))
    (hn : ∀ᶠ j in atTop, ∀ y, 0≤f j y) (hb : ∀ᶠ j in atTop, (∫ y, f j y) ≤ C) (t : ℝ) :
    ∃ y∈Ioo t (t+1), ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ j, f (p j) y ≤ C+2 := by
  have hs : ∃ y∈Ioo t (t+1), ∃ᶠ j in atTop, f j y ≤ C+2 := by
    by_contra h
    let L := (Ioo t (t+1)).indicator (fun _ => C+2)
    have hl : Integrable L := ((integrableOn_const (μ:=volume) (s:=Ioo t (t+1))
      (C:=C+2)).mpr (Or.inr measure_Ioo_lt_top)).integrable_indicator measurableSet_Ioo
    have hm : (∫ y, L y)=C+2 := by
      unfold L
      rw [integral_indicator_const _ measurableSet_Ioo,Real.volume_real_Ioo,
        add_sub_cancel_left,max_eq_left zero_le_one,smul_eq_mul,one_mul]
    have hx : ∀ᵐ y ∂volume, ∀ r : ℝ, r<L y → ∀ᶠ j in atTop, r≤f j y := by
      filter_upwards with y
      intro r hr
      by_cases hy : y∈Ioo t (t+1)
      · have ht : ¬∃ᶠ j in atTop, f j y≤C+2 := fun h' => h ⟨y,hy,h'⟩
        rw [show L y=C+2 from indicator_of_mem hy _] at hr
        exact (not_frequently.mp ht).mono fun _ hj => hr.le.trans (not_le.mp hj).le
      rw [show L y=0 from indicator_of_not_mem hy _] at hr
      exact hn.mono fun _ hj => hr.le.trans (hj y)
    have ht := XT.fatou hi (hn.mono fun _ hj => Eventually.of_forall hj) hl hx
      (C+1) (by rw [hm];linarith)
    obtain ⟨_,h₁,h₂⟩ := (ht.and hb).exists
    linarith only [h₁,h₂]
  obtain ⟨y,hy,h⟩ := hs
  exact ⟨y,hy,extraction_of_frequently_atTop h⟩

theorem two {f : ℕ → ℝ → ℝ} (hi : ∀ᶠ j in atTop, Integrable (f j))
    (hn : ∀ᶠ j in atTop, ∀ y, 0≤f j y) (hb : ∀ᶠ j in atTop, (∫ y, f j y) ≤ C) :
    ∃ y t : ℝ, 0<y ∧ y<t ∧ ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ j, f (p j) y≤C+2 ∧ f (p j) t≤C+2 := by
  obtain ⟨y,hy,p,hp,hw⟩ := height hi hn hb 0
  have ht := hp.tendsto_atTop
  obtain ⟨t,ht',q,hq,hv⟩ := height (f:=f ∘ p) (ht.eventually hi) (ht.eventually hn)
    (ht.eventually hb) y
  exact ⟨y,t,hy.1,ht'.1,p ∘ q,hp.comp hq,fun j => ⟨hw _,hv j⟩⟩

theorem select (hk : PR.Solid Y) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j)
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hg : ∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s)
    (htv : ∀ᶠ j in atTop, BL.tv (G j) (g j) ≤ C*(l j*d j)) :
    ∃ y t B : ℝ, 0<y ∧ y<t ∧ ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ j, XU.density (G (p j)) (g (p j)) (l (p j)*d (p j)) y ≤ B ∧
        XU.density (G (p j)) (g (p j)) (l (p j)*d (p j)) t ≤ B := by
  let f := fun j => XU.density (G j) (g j) (l j*d j)
  let a := 1/(volume.real Y*FG.J (m+2) s 0)
  have ha : 0<a := one_div_pos.mpr (mul_pos hk.pos (FG.J_pos hs))
  have hp := XU.peak_limit hk hr hl hl' hs hG
  have hi : ∀ᶠ j in atTop, Integrable (f j) := (hG.and hg).mono fun j hj =>
    XU.density_int hj.1.1 hj.2.1 _
  have hn : ∀ᶠ j in atTop, ∀ y, 0≤f j y :=
    hG.mono fun j hj => XU.density_nonneg hj.1 (mul_pos (hl j) (hd j)) _
  have hb : ∀ᶠ j in atTop, (∫ y, f j y) ≤ 4*|C|/a := by
    filter_upwards [hG,hg,htv,hp.eventually_const_lt (half_lt_self ha)] with j hj hq ht hp'
    have hd₀ := mul_pos (hl j) (hd j)
    have hv := hj.1.M_eq.1
    unfold f XU.density
    rw [integral_div,(HI.height_tv hv hj.1 hq.1).2,div_le_div_iff₀ (mul_pos hv hd₀) ha]
    have hc := ht.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hd₀.le)
    linarith only [mul_le_mul_of_nonneg_right hc ha.le,
      mul_le_mul_of_nonneg_right hp'.le (mul_nonneg (abs_nonneg C) hd₀.le)]
  obtain ⟨y,t,hy,ht,p,hs',hj⟩ := two hi hn hb
  exact ⟨y,t,_,hy,ht,p,hs',hj⟩

end Planar.YL
