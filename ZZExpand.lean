import ZZSelect
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZZ
open Dimension ND Ref BP BL HG HI XT
variable {n : ℕ} {s u v a b r y d k : ℝ} {f g : Space n → ℝ}


variable {f₁ g₁ : ℕ → Space n → ℝ} {D c l : ℕ → ℝ} {B C : ℝ} {W : ℝ → ℝ}


theorem expand (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hD : ∀ j,0<D j) (hD' : Tendsto D atTop (𝓝 0))
    (hl : ∀ j,0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hg : ∀ᶠ j in atTop, Law s (f₁ j) ∧ Law s (g₁ j) ∧ BL.mean (g₁ j)=Center.mu n s)
    (hC : 0<C) (hc : Tendsto c atTop (𝓝 C))
    (hv : ∀ y>0, Tendsto (fun j => (volume.real (level (f₁ j) y)-c j*(T s y+2*l j)^n)/D j)
      atTop (𝓝 0))
    (ha : ∀ᵐ y ∂volume, Tendsto (fun j => XU.density (f₁ j) (g₁ j) (D j) y)
      atTop (𝓝 (W y))) :
    ∃ (p : ℕ → ℕ) (A L : ℝ), StrictMono p ∧ ∀ y>0,
      Tendsto (fun j => (volume.real (level (f₁ (p j)) y) -
        volume.real (slice (g₁ (p j)) (M (f₁ (p j))) y))/D (p j))
        atTop (𝓝 ((T s y)^(n-1)*(A*T s y+L))) := by
  obtain ⟨a,b,hab⟩ := encode hn hs hg
  have h : ∀ᵐ y ∂volume, 0<y → ∃ K : ℝ, ∀ᶠ j in atTop,
      |c j*(T s y+2*l j)^n-(max (a j*T s y+b j) 0)^n|≤K*D j := by
    filter_upwards [ha] with y hy
    intro hy'
    have hw := (hv y hy').abs
    rw [abs_zero] at hw
    refine ⟨(W y+1)/Real.exp (-y)+1,?_⟩
    filter_upwards [hab,hg,hy.eventually_lt_const (lt_add_one _),
      hw.eventually_lt_const one_pos] with j hj h₁ h₂ h₃
    rw [abs_div,abs_of_pos (hD j),div_lt_iff₀ (hD j)] at h₃
    have h₄ := ((signed_int h₁.1 h₁.2.1 (hD j)).2.2 y).trans h₂.le
    rw [signedLoss,abs_div,abs_of_pos (hD j),div_le_iff₀ (hD j),abs_mul,
      abs_of_pos (Real.exp_pos _),mul_comm (Real.exp _),←le_div_iff₀ (Real.exp_pos _),
      mul_div_right_comm] at h₄
    rw [←hj y,add_mul]
    exact (abs_sub_le _ (volume.real (level (f₁ j) y)) _).trans (by
      rw [abs_sub_comm _ (volume.real (level (f₁ j) y)),add_comm _ (1*D j)]
      exact add_le_add h₃.le h₄)
  obtain ⟨u,hu,hu'⟩ := side h (show (0:ℝ)<1 by norm_num)
  obtain ⟨v,hv',hv''⟩ := side h (show (1:ℝ)<2 by norm_num)
  obtain ⟨K,hK⟩ := hu' hu.1
  obtain ⟨J,hJ⟩ := hv'' (zero_lt_one.trans hv'.1)
  obtain ⟨p,A,L,hp,hp'⟩ := volume_expand (a:=a) (b:=b) (B:=max K J)
    hn hC hc hD hD' hl hl' (T_pos s hu.1) (T_strict s (hu.2.trans hv'.1)) (by
      intro t ht
      rcases mem_insert_iff.mp ht with ht|ht
      · rw [ht]
        exact hK.mono fun j hj => hj.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hD j).le)
      rw [mem_singleton_iff.mp ht]
      exact hJ.mono fun j hj => hj.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hD j).le))
  refine ⟨p,A,L,hp,fun y hy => ?_⟩
  have hh := ((hv y hy).comp hp.tendsto_atTop).add (hp' _ (T_pos s hy))
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [hp.tendsto_atTop.eventually hab] with j hj
  simp only [Function.comp_apply,hj y,←add_div,sub_add_sub_cancel]

end Planar.ZZ
