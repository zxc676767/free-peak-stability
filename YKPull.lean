import YKCovariant
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YK
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β k₀ δ ε M : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F G : Dir n → ℝ} {ω : Dir n} {p : Dual n}

variable {a b r : ℕ → ℝ} {U V : ℕ → Space n} {α β ρ : ℝ} {u v : Space n}

private theorem close_scale (hd : ∀ j,0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (ha : Tendsto (fun j => (a j-1)/d j) atTop (𝓝 α)) : Tendsto a atTop (𝓝 1) := by
  have ht := (hd'.mul ha).const_add 1
  rw [zero_mul,add_zero] at ht
  exact ht.congr' (Eventually.of_forall fun j => QB.scale_identity (hd j) _)

/-- Covariance reduces two moving homotheties to a single translated dilation.
The signed perturbation of each scale is free. -/
theorem two_shells [Nontrivial (Space n)] (h : QC.Motion K S H d F)
    (ha : Tendsto (fun j => (a j-1)/d j) atTop (𝓝 α))
    (hb : Tendsto (fun j => (b j-1)/d j) atTop (𝓝 β))
    (hu : Tendsto (fun j => (d j)⁻¹ • U j) atTop (𝓝 u))
    (hv : Tendsto (fun j => (d j)⁻¹ • V j) atTop (𝓝 v)) :
    Tendsto (fun j => waste (shell (S j) (U j) (a j)) (shell (H j) (V j) (b j))/d j)
      atTop (𝓝 0) := by
  have ht := close_scale h.scale h.small ha
  have hs := close_scale h.scale h.small hb
  let κ := fun j => max (1/2) (b j/a j)
  let z := fun j => (a j)⁻¹ • (V j-U j)
  have hk (j) : 0<κ j := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hh : Tendsto (fun j => b j/a j) atTop (𝓝 1) := by
    simpa using hs.div ht one_ne_zero
  have he : ∀ᶠ j in atTop, κ j=b j/a j :=
    (hh.eventually_const_lt (by norm_num : (1:ℝ)/2<1)).mono fun _ hj => max_eq_right hj.le
  have ha' : Tendsto (fun j => (κ j-1)/d j) atTop (𝓝 (β-α)) := by
    have h₀ := (hb.sub ha).div ht one_ne_zero
    rw [div_one] at h₀
    refine h₀.congr' ?_
    filter_upwards [he,ht.eventually_const_lt zero_lt_one] with j hj hj'
    rw [hj,Pi.div_apply,←sub_div,sub_sub_sub_cancel_right,div_div,mul_comm (d j),←div_div,
      sub_div,div_self hj'.ne']
  have hz : Tendsto (fun j => (d j)⁻¹ • z j) atTop (𝓝 (v-u)) := by
    have h₀ := (ht.inv₀ one_ne_zero).smul (hv.sub hu)
    rw [inv_one,one_smul] at h₀
    refine h₀.congr' (Eventually.of_forall fun j => ?_)
    dsimp only [z]
    rw [←smul_sub,smul_comm]
  have hw := (envelope h hk ha' hz).2.2
  have hw' := (ht.pow n).mul hw
  rw [mul_zero] at hw'
  refine squeeze_zero' (Eventually.of_forall fun j =>
    div_nonneg (waste_nonneg _ _) (h.scale j).le) ?_ hw'
  filter_upwards [he,ht.eventually_const_lt zero_lt_one] with j hj hj'
  have hl := waste_shell (h.left j) (QB.shell_body (h.right j) (hk j) (z j)) (U j) hj'
  rw [hj,show z j=(a j)⁻¹ • (V j-U j) from rfl,compose _ _ _ hj'] at hl
  change _ ≤ a j^n * (waste (S j) (shell (H j) (z j) (κ j))/d j)
  rw [hj,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hl (h.scale j).le

set_option maxHeartbeats 400000 in
theorem rescaled [Nontrivial (Space n)] (h : QC.Motion K S H (fun j => d j*r j) F)
    (hr : Tendsto r atTop (𝓝 ρ)) (hr' : 0<ρ)
    (ha : Tendsto (fun j => (a j-1)/d j) atTop (𝓝 α))
    (hb : Tendsto (fun j => (b j-1)/d j) atTop (𝓝 β))
    (hu : Tendsto (fun j => (d j)⁻¹ • U j) atTop (𝓝 u))
    (hv : Tendsto (fun j => (d j)⁻¹ • V j) atTop (𝓝 v)) :
    Tendsto (fun j => waste (shell (S j) (U j) (a j)) (shell (H j) (V j) (b j))/d j)
      atTop (𝓝 0) := by
  have h₁ := ha.div hr hr'.ne'
  have h₂ := hb.div hr hr'.ne'
  have h₃ := (hr.inv₀ hr'.ne').smul hu
  have h₄ := (hr.inv₀ hr'.ne').smul hv
  have h₁' : Tendsto (fun j => (a j-1)/(d j*r j)) atTop (𝓝 (α/ρ)) :=
    h₁.congr' (Eventually.of_forall fun _ => div_div ..)
  have h₂' : Tendsto (fun j => (b j-1)/(d j*r j)) atTop (𝓝 (β/ρ)) :=
    h₂.congr' (Eventually.of_forall fun _ => div_div ..)
  simp only [smul_smul,←mul_inv_rev] at h₃ h₄
  have ht := hr.mul (two_shells (a:=a) (b:=b) (U:=U) (V:=V) (α:=α/ρ) (β:=β/ρ)
    (u:=ρ⁻¹ • u) (v:=ρ⁻¹ • v) h h₁' h₂' h₃ h₄)
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  have he : r j ≠ 0 := right_ne_zero_of_mul (h.scale j).ne'
  rw [←div_div,mul_div_cancel₀ _ he]

end Planar.YK
