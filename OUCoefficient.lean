import OUVolume
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OU
open Dimension NI ND NP NJ OQ ON
variable {n m : ℕ} {A B K D : Set (Space n)} {p : Dual n}
  {X Y Z W : Set (Space (m+2))} {x t a b τ r c : ℝ}
variable {s u : ℝ}
open ND Ref

theorem mixed_coefficients (hx : PR.Solid X) (hy : PR.Solid Y)
    {P : Polynomial ℝ}
    (he : ∀ t≥0, P.eval t=(1+t)^(m+2)*(path X Y).eval (t/(1+t))) :
    (NI.first (m+2) (volume.real X) P)^2 -
      NI.second (m+2) (volume.real X) P = Q X X Y := by
  have hh := radial_energy hx hy zero_lt_one
  rw [one_smul] at hh
  have hu := reparam (m:=m) (s:=1) (r:=1) (P:=P) (R:=path X Y)
    (fun t ht => by simpa only [one_mul] using he t ht.1)
    (fun t ht => by rw [one_mul];exact add_pos_of_pos_of_nonneg zero_lt_one ht.1)
  obtain ⟨h₁,h₂⟩ := ON.shifted P 0
  simp only [map_zero,zero_add,Polynomial.comp_X] at h₁ h₂
  rw [NI.first,NI.second,h₁,h₂,hu.1,hu.2,hh,ON.curvature,ON.logSlope,
    OQ.start hx hy,show ((m+2:ℕ):ℝ)-1=((m+1:ℕ):ℝ) by push_cast;ring]
  have hv := hx.pos
  field_simp
  ring

theorem mixed_volume (hk : PR.Solid K) (hd : PR.Solid D) (hu : 0<u) (ht : 0<t) :
    volume.real (u • K+t • D) = u^n*volume.real (K+(t/u) • D) := by
  have hs : u • K+t • D = u • ((1:ℝ) • K+(t/u) • D) := by
    apply eq_support (solid_mix hk hd u ht)
      (solid_scaled (solid_mix hk hd 1 (div_pos ht hu)) hu)
    intro p
    rw [layer_support hk hd hu.le ht,sup_scaled (solid_mix hk hd 1 (div_pos ht hu)) hu,
      layer_support hk hd zero_le_one (div_pos ht hu),one_mul,mul_add,←mul_assoc,
      mul_div_cancel₀ _ hu.ne']
  rw [hs,one_smul,smul_volume _ hu.le]

/-- The leading coefficient applies to all laws with these level
volumes, whether or not they were made by a particular construction. -/
theorem actual_variance (hx : PR.Solid X) (hy : PR.Solid Y)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (f : ℝ → Space (m+2) → ℝ)
    (hf : ∀ᶠ τ in 𝓝[>] (0:ℝ), Law s (f τ) ∧ ∀ y>0,
      volume.real (level (f τ) y)=volume.real (T s y • X+τ • Y)) :
    Tendsto (fun τ => V.errorV s (f τ)/τ^2) (𝓝[>] 0) (𝓝 (Q X X Y)) := by
  obtain ⟨P,hP,h₀,he⟩ := positive_polynomial hx hy
  rw [←mixed_coefficients hx hy he]
  apply FG.expansion hs _ _ (volume.real X) (NI.tail (volume.real X) P)
  filter_upwards [eventually_mem_nhdsWithin,hf] with τ hτ h
  have hp : 0<τ := hτ
  refine ⟨h.1,fun y hy' => ?_⟩
  have hu := T_pos s hy'
  have ht := div_pos hp hu
  rw [h.2 y hy',mixed_volume hx hy hu hp,←positive_volume hx hy ht,←he _ ht.le]
  exact NI.poly_formula hP hx.pos h₀ hu τ

end Planar.OU