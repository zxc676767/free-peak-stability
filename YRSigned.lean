import YRBase
import XUReverse

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YR
open Dimension NP NJ OP OQ BL
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)}
  {F : Dir n → ℝ} {d k : ℕ → ℝ} {Z : ℕ → Space n} {β : ℝ} {x : Space n}

theorem normalize (hn : 0<n)
    (h : Strong (fun j ω => (power (S j) ω-power (H j) ω)/d j)
      (fun ω => (n:ℝ)*power K ω*F ω)) :
    Strong (fun j ω => (power (S j) ω-power (H j) ω)/((n:ℝ)*d j))
      (fun ω => power K ω*F ω) := by
  have hn' : (n:ℝ)≠0 := by positivity
  refine (h.scale (tendsto_const_nhds (x:=(n:ℝ)⁻¹))).congr
    (Eventually.of_forall fun j ω => ?_) (fun ω => ?_)
  · rw [inv_mul_eq_div,div_div,mul_comm (d j)]
  rw [←mul_assoc,inv_mul_cancel_left₀ hn']

theorem radial [Nontrivial (Space n)] (h : QC.Motion K S H d F) :
    Strong (fun j ω => (power (S j) ω-power (H j) ω)/((n:ℝ)*d j))
      (fun ω => power K ω*F ω) := by
  obtain ⟨_,_,hi⟩ := PC.inner h.body h.interior h.left h.first
  obtain ⟨_,_,hj⟩ := PC.inner h.body h.interior h.right h.last
  refine normalize h.pos ⟨?_,?_,QA.radial_limit h.pos h.body h.interior h.left h.right
    h.first h.last h.scale (good_two h.square) h.trace₁ h.trace₂⟩
  · filter_upwards [hi,hj] with j hs hh
    exact (((power_mass h.pos (h.left j) hs.1).1).sub
      (power_mass h.pos (h.right j) hh.1).1).div_const _
  simpa only [mul_assoc] using (QC.rate_int h.body h.interior h.square).const_mul (n:ℝ)

theorem affine (hn : 0<n) (hk : PR.Solid K) (hz : 0∈interior K)
    (hh : Near K H) (hv : ∀ j, PR.Solid (H j))
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0)) (hκ : ∀ j, 0<k j)
    (ha : Tendsto (fun j => (k j-1)/d j) atTop (𝓝 β))
    (hb : Tendsto (fun j => (d j)⁻¹ • Z j) atTop (𝓝 x)) :
    Strong (fun j ω => (power (shell (H j) (Z j) (k j)) ω-power (H j) ω)/((n:ℝ)*d j))
      (fun ω => power K ω*(β+nu K 0 ω x)) := by
  obtain ⟨_,hj,hi⟩ := QB.shell_geometry hk hz hh hv hd hd' hκ ha hb
  refine normalize hn ⟨?_,QB.limit_integrable hk hz β x,
    QB.power_limit hn hk hz hh hv hd hd' hκ ha hb⟩
  filter_upwards [hi] with j ht
  exact (((power_mass hn (hj j) ht.2).1).sub (power_mass hn (hv j) ht.1).1).div_const _

theorem difference (hr : Strong (fun j ω => (power (S j) ω-power (H j) ω)/((n:ℝ)*d j))
    (fun ω => power K ω*F ω))
    (ht : Strong (fun j ω => (power (shell (H j) (Z j) (k j)) ω-power (H j) ω)/((n:ℝ)*d j))
      (fun ω => power K ω*(β+nu K 0 ω x))) :
    Strong (fun j ω => (power (S j) ω-power (shell (H j) (Z j) (k j)) ω)/((n:ℝ)*d j))
      (fun ω => power K ω*(F ω-(β+nu K 0 ω x))) := by
  refine (hr.sub ht).congr (Eventually.of_forall fun j ω => ?_) (fun ω => ?_)
  · rw [←sub_div,sub_sub_sub_cancel_right]
  rw [mul_sub]

theorem signed_strong [Nontrivial (Space n)] (h : QC.Motion K S H d F) (hκ : ∀ j, 0<k j)
    (ha : Tendsto (fun j => (k j-1)/d j) atTop (𝓝 β))
    (hb : Tendsto (fun j => (d j)⁻¹ • Z j) atTop (𝓝 x)) :
    Strong (fun j ω => (power (S j) ω-power (shell (H j) (Z j) (k j)) ω)/((n:ℝ)*d j))
      (fun ω => power K ω*(F ω-(β+nu K 0 ω x))) :=
  difference (radial h) (affine h.pos h.body h.interior h.last h.right h.scale h.small hκ ha hb)

/-- Signed radial variation relative to a moving translated dilation. The
orientation is the first body minus the transformed second body. -/
theorem signed [Nontrivial (Space n)] (h : QC.Motion K S H d F) (hκ : ∀ j, 0<k j)
    (ha : Tendsto (fun j => (k j-1)/d j) atTop (𝓝 β))
    (hb : Tendsto (fun j => (d j)⁻¹ • Z j) atTop (𝓝 x)) :
    Tendsto (fun j => ∫ ω, |(power (S j) ω-power (shell (H j) (Z j) (k j)) ω)/((n:ℝ)*d j) -
      power K ω*(F ω-(β+nu K 0 ω x))| ∂σ n) atTop (𝓝 0) :=
  (signed_strong h hκ ha hb).error

end Planar.YR
