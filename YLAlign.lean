import YLPoint
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YL
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s y t C : ℝ} {Y : Set (Space (m+2))}
  {G g : ℕ → Space (m+2) → ℝ} {d l : ℕ → ℝ} {E : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

variable {n : ℕ} {K : Set (Space n)} {P Q S H : ℕ → Set (Space n)}
  {k ρ : ℕ → ℝ} {z : ℕ → Space n} {f : Dir n → ℝ} {a B₁ B₂ : ℝ}

/-- Comparing two levels through the same homothety costs only the sum of
their errors, with a Jacobian that converges to one. -/
theorem align [Nontrivial (Space n)]
    (hm : QC.Motion K S H (fun j => d j * ρ j) f)
    (hk : ∀ j, 0<k j) (hd : ∀ j, 0<d j)
    (ha : 0<a) (hρ : Tendsto ρ atTop (𝓝 a))
    (he : ∀ᶠ j in atTop, P j=shell (Q j) (z j) (k j) ∧ IsCompact (P j))
    (hp : Tendsto (fun j => volume.real (P j)) atTop (𝓝 (volume.real K)))
    (hq : Tendsto (fun j => volume.real (Q j)) atTop (𝓝 (volume.real K)))
    (h₁ : 0≤B₁) (h₂ : 0≤B₂)
    (hb : ∀ᶠ j in atTop, delta (S j) (P j) ≤ B₁*d j)
    (hc : ∀ᶠ j in atTop, delta (H j) (Q j) ≤ B₂*d j) :
    ∃ (p : ℕ → ℕ) (β : ℝ) (x : Space n), StrictMono p ∧
      Tendsto (fun j => (k (p j)-1)/(d (p j)*ρ (p j))) atTop (𝓝 β) ∧
      Tendsto (fun j => (d (p j)*ρ (p j))⁻¹ • z (p j)) atTop (𝓝 x) := by
  have hv := hm.body.pos
  have hu : Tendsto (fun j => k j ^ n) atTop (𝓝 1) := by
    have ht := hp.div hq hv.ne'
    rw [div_self hv.ne'] at ht
    refine ht.congr' ?_
    filter_upwards [he,hq.eventually_const_lt hv] with j hj ht'
    rw [Pi.div_apply,hj.1,shell_vol _ _ (hk j).le,mul_div_cancel_right₀ _ ht'.ne']
  have hw : ∀ᶠ j in atTop,
      delta (S j) (shell (H j) (z j) (k j))/(d j*ρ j) ≤ (B₁+2*B₂)/(a/2) := by
    filter_upwards [he,hb,hc,hu.eventually_lt_const (by norm_num : (1:ℝ)<2),
      hρ.eventually_const_lt (half_lt_self ha)] with j hj hb' hc' hu' ha'
    have hv' := delta_triangle (hm.left j).compact hj.2
      (QB.shell_body (hm.right j) (hk j) (z j)).compact
    rw [delta_symm (P j),hj.1,delta_shell _ _ _ (hk j)] at hv'
    rw [hj.1] at hb'
    have h₃ := (mul_le_mul_of_nonneg_right hu'.le (delta_nn (H j) (Q j))).trans
      (mul_le_mul_of_nonneg_left hc' (by norm_num))
    rw [div_le_div_iff₀ (hm.scale j) (half_pos ha)]
    refine (mul_le_mul_of_nonneg_right (hv'.trans (add_le_add hb' h₃)) (half_pos ha).le).trans ?_
    rw [show (B₁*d j+2*(B₂*d j))*(a/2)=(B₁+2*B₂)*(d j*(a/2)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha'.le (hd j).le) (by positivity)
  obtain ⟨p,β,x,hp',ha',hx,_⟩ := hm.compact hk hw
  exact ⟨p,β,x,hp',ha',hx⟩

end Planar.YL
