import BBZCompact
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBZ
open Dimension ND HG BL Ref
variable {n : ℕ} {s y t C a r u v : ℝ} {K P W : Set (Space n)} {x : Space n}
  {f g : Space n → ℝ} {G H : ℕ → Space n → ℝ} {d : ℕ → ℝ}

variable {A Q : ℕ → Set (Space n)} {k : ℕ → ℝ} {z : ℕ → Space n} {B₁ B₂ : ℝ}

theorem align (hn : 0<n) (hk : PR.Solid K) (hz : 0∈K)
    (hκ : ∀ j, 0<k j) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (he : ∀ᶠ j in atTop, A j=shell (Q j) (z j) (k j) ∧ IsCompact (A j))
    (hp : Tendsto (fun j => volume.real (A j)) atTop (𝓝 (volume.real K)))
    (hq : Tendsto (fun j => volume.real (Q j)) atTop (𝓝 (volume.real K)))
    (hb : ∀ᶠ j in atTop, delta K (A j) ≤ B₁*d j)
    (hc : ∀ᶠ j in atTop, delta K (Q j) ≤ B₂*d j) :
    ∃ (p : ℕ → ℕ) (β : ℝ) (x : Space n), StrictMono p ∧
      Tendsto (fun j => (k (p j)-1)/d (p j)) atTop (𝓝 β) ∧
      Tendsto (fun j => (d (p j))⁻¹ • z (p j)) atTop (𝓝 x) := by
  have hv := hk.pos
  have hu : Tendsto (fun j => k j ^ n) atTop (𝓝 1) := by
    have ht := hp.div hq hv.ne'
    rw [div_self hv.ne'] at ht
    refine ht.congr' ?_
    filter_upwards [he,hq.eventually_const_lt hv] with j hj ht'
    rw [Pi.div_apply,hj.1,shell_vol _ _ (hκ j).le,mul_div_cancel_right₀ _ ht'.ne']
  refine compact (B:=B₁+2*B₂) hn hk hz hd hd' hκ ?_
  filter_upwards [he,hb,hc,hu.eventually_lt_const (by norm_num : (1:ℝ)<2)] with j hj hb' hc' hu'
  have hv' := delta_triangle hk.compact hj.2 (QB.shell_body hk (hκ j) (z j)).compact
  rw [delta_symm (A j),hj.1,delta_shell _ _ _ (hκ j)] at hv'
  rw [hj.1] at hb'
  have h₃ := (mul_le_mul_of_nonneg_right hu'.le (delta_nn K (Q j))).trans
    (mul_le_mul_of_nonneg_left hc' (by norm_num))
  rw [div_le_iff₀ (hd j)]
  exact (hv'.trans (add_le_add hb' h₃)).trans (le_of_eq (by ring))

end Planar.BBZ

