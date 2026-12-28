import PCGauge
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

variable {X Y Z W : Set (Space (m+2))}
  {F : ℝ → Space (m+2) → ℝ} {P : ι → Dual (m+2)}
  {u₀ : Space (m+2)} {x : ℝ}


theorem peak_limit (hx : PR.Solid X) (hy : PR.Solid Y)
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hf : ∀ᶠ τ in 𝓝[>] (0:ℝ), Law s (F τ) ∧ ∀ y>0,
      volume.real (level (F τ) y)=volume.real (T s y • X+τ • Y)) :
    Tendsto (fun τ => M (F τ)) (𝓝[>] 0)
      (𝓝 ((volume.real X*FG.J (m+2) s 0)⁻¹)) := by
  obtain ⟨H,hP,h₀,he⟩ := OU.positive_polynomial hx hy
  let V := volume.real X
  let x := NI.first (m+2) V H
  let z := NI.second (m+2) V H
  let A := NI.tail V H
  have hh : ∀ᶠ τ in 𝓝[>] (0:ℝ), Law s (F τ) ∧ ∀ y > 0,
      volume.real (level (F τ) y) = V*FG.poly m x z A τ (T s y) := by
    filter_upwards [eventually_mem_nhdsWithin,hf] with τ hτ h
    have hp : 0<τ := hτ
    refine ⟨h.1,fun y hy' => ?_⟩
    have hu := T_pos s hy'
    have ht := div_pos hp hu
    rw [h.2 y hy',OU.mixed_volume hx hy hu hp,←OU.positive_volume hx hy ht,←he _ ht.le]
    exact NI.poly_formula hP hx.pos h₀ hu τ
  have hm := FG.peak_mass hs x z V A F hh
  have h : Continuous (fun t => V*FG.series m s x z (FG.rest m s A) t 0) := by
    unfold FG.series FG.rest
    fun_prop
  have h' := h.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  simp only [FG.series,mul_zero,zero_mul,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_pow (by decide : (3:ℕ) ≠ 0)] at h'
  refine (h'.inv₀ (mul_pos hx.pos (FG.J_pos hs)).ne').congr' ?_
  filter_upwards [hm] with τ hτ
  rw [mul_assoc] at hτ
  have hv := ((eq_div_iff (right_ne_zero_of_mul_eq_one hτ)).mpr hτ).symm
  rw [one_div] at hv
  exact hv

end Planar.PC