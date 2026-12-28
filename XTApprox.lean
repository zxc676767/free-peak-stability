import FPBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.XT
open ND Dimension

theorem approximate {n : ℕ} {s C : ℝ} {G : ℕ → Space n → ℝ} {d : ℕ → ℝ}
    (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hG : ∀ᶠ j in atTop, Law s (G j))
    (hd : ∀ j, 0<d j)
    (h : Tendsto (fun j => FP.dist s (G j)/d j) atTop (𝓝 C)) :
    ∃ g : ℕ → Space n → ℝ, (∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j)=Center.mu n s) ∧
      Tendsto (fun j => BL.tv (G j) (g j)/d j) atTop (𝓝 C) := by
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have aux (j : ℕ) : ∃ g : Space n → ℝ, Law s (G j) →
      Law s g ∧ BL.mean g=Center.mu n s ∧ BL.tv (G j) g<FP.dist s (G j)+ε j*d j := by
    by_cases hj : Law s (G j)
    · suffices ∃ g, Law s g ∧ BL.mean g=Center.mu n s ∧
          BL.tv (G j) g<FP.dist s (G j)+ε j*d j by
        obtain ⟨g,hg⟩ := this
        exact ⟨g,fun _ => hg⟩
      by_contra! h₀
      have hu := FP.lower hj hn hs h₀
      exact (not_lt.mpr hu) (lt_add_of_pos_right _ (mul_pos (by unfold ε; positivity) (hd j)))
    exact ⟨0,fun h' => (hj h').elim⟩
  choose g hg using aux
  have h₁ := h.add he
  rw [add_zero] at h₁
  refine ⟨g,hG.mono fun j hj => ⟨(hg j hj).1,(hg j hj).2.1⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h h₁ ?_ ?_⟩
  · filter_upwards [hG] with j hj
    exact div_le_div_of_nonneg_right (FP.upper (hg j hj).1 (hg j hj).2.1) (hd j).le
  filter_upwards [hG] with j hj
  rw [div_le_iff₀ (hd j),add_mul,div_mul_cancel₀ _ (hd j).ne']
  exact (hg j hj).2.2.le

private theorem threshold {r B V J A : ℝ} (hr : 0≤r) (hv : 0<V) (hJ : 0<J) (ha : 0<A)
    (h : r<B*A/(2*(V*J))) :
    ∃ b : ℝ, 0<b ∧ b<B/V ∧ r<b*A/(2*J) := by
  have hu : r*(2*J)/A<B/V := by
    rw [div_lt_div_iff₀ ha hv]
    linarith only [(lt_div_iff₀ (by positivity : (0:ℝ)<2*(V*J))).mp h]
  obtain ⟨b,h₁,h₂⟩ := exists_between hu
  exact ⟨b,(by positivity : 0≤r*(2*J)/A).trans_lt h₁,h₂,
    (lt_div_iff₀ (by positivity)).mpr ((div_lt_iff₀ ha).mp h₁)⟩

theorem converge_of_upper {V J A B : ℝ} {p q d : ℕ → ℝ} (hv : 0<V) (hJ : 0<J) (ha : 0<A)
    (hd : ∀ j, 0<d j) (hp : ∀ᶠ j in atTop, 0≤p j)
    (hl : ∀ b : ℝ, 0<b → b<B/V → ∀ᶠ j in atTop, (b*A/(2*J))*d j≤p j)
    (hu : ∀ᶠ j in atTop, p j≤q j)
    (hq : Tendsto (fun j => q j/d j) atTop (𝓝 (B*A/(2*(V*J))))) :
    Tendsto (fun j => p j/d j) atTop (𝓝 (B*A/(2*(V*J)))) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr
    rcases lt_or_ge r 0 with h|h
    · filter_upwards [hp] with j hj
      exact h.trans_le (div_nonneg hj (hd j).le)
    obtain ⟨b,hb,hb',hr'⟩ := threshold h hv hJ ha hr
    filter_upwards [hl b hb hb'] with j hj
    exact hr'.trans_le ((le_div_iff₀ (hd j)).mpr hj)
  intro r hr
  filter_upwards [hu,hq.eventually_lt_const hr] with j hj hj'
  exact (div_le_div_of_nonneg_right hj (hd j).le).trans_lt hj'

end Planar.XT
