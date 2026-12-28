import OQSharp

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T L : ℕ → Set (Space (m+2))}

theorem root_exact (hx : PR.Solid X) (hy : PR.Solid Y)
    (hX : volume.real X=1) (hY : volume.real Y=1)
    (ha : 0<a) (ht : t∈Ioo (0:ℝ) 1) :
    ∃ r∈Ioo (0:ℝ) 1, size X Y t=1+
      ((m+1:ℕ):ℝ)/2*t*(1-t)*size X Y r*a^2*energy X Y a r := by
  let P := path X Y
  have hp (s) (hs : s∈Icc (0:ℝ) 1) : 0<P.eval s := pos hx hy hs
  have h₁ (s) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivAt (ON.radius m P) (deriv (ON.radius m P) s) s :=
    (radius_diff m (hp s hs)).differentiableAt.hasDerivAt
  have h₂ (s) (hs : s∈Ioo (0:ℝ) 1) :=
    radius_second m (hp s (Ioo_subset_Icc_self hs))
  obtain ⟨r,hr,he⟩ := ON.rolle ht h₁ h₂
  refine ⟨r,hr,?_⟩
  have hv (s) (hs : s∈Icc (0:ℝ) 1) : size X Y s=ON.radius m P s := by
    rw [size,ON.radius,value hx hy hs]
  have h₀ : ON.radius m P 0=1 := by
    rw [←hv 0 ⟨le_rfl,zero_le_one⟩,size,left hy,hX,Real.one_rpow]
  have h₁' : ON.radius m P 1=1 := by
    rw [←hv 1 ⟨zero_le_one,le_rfl⟩,size,right hx,hY,Real.one_rpow]
  rw [hv t (Ioo_subset_Icc_self ht),hv r (Ioo_subset_Icc_self hr),he,chord,h₀,h₁',energy]
  dsimp only [P]
  field_simp
  ring

theorem above (hx : PR.Solid X) (hy : PR.Solid Y)
    (hX : volume.real X=1) (hY : volume.real Y=1) (ht : t∈Ioo (0:ℝ) 1) :
    1≤size X Y t := by
  obtain ⟨r,hr,he⟩ := root_exact hx hy hX hY zero_lt_one ht
  have hp : 0<size X Y r := Real.rpow_pos_of_pos (stable hx hy (Ioo_subset_Icc_self hr)).pos _
  have hh := nn hx hy 1 hr
  have h₁ := ht.1
  have h₂ := sub_pos.mpr ht.2
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem select (hx : PR.Solid X) (hy : PR.Solid Y)
    (hX : volume.real X=1) (hY : volume.real Y=1) (ha : 0<a) (ht : t∈Ioo (0:ℝ) 1) :
    ∃ r∈Ioo (0:ℝ) 1, ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)*energy X Y a r ≤
      excess X Y a t := by
  obtain ⟨r,hr,he⟩ := root_exact hx hy hX hY ha ht
  have hu := above hx hy hX hY ht
  have hv := LW.growth (by omega : 0<m+2) zero_le_one hu
  rw [one_pow,one_pow,mul_one,show size X Y t^(m+2)=volume.real (ON.segment X Y t) from
    CX.rroot measureReal_nonneg (by omega)] at hv
  refine ⟨r,hr,(le_div_iff₀ (sq_pos_of_pos ha)).mpr (le_trans ?_ hv)⟩
  rw [he,add_sub_cancel_left]
  have hp := nn hx hy a hr
  have ht₀ := ht.1
  have ht₁ := sub_pos.mpr ht.2
  have hh := mul_le_mul_of_nonneg_left (above hx hy hX hY hr)
    (show 0≤((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)*a^2*energy X Y a r by positivity)
  linarith only [hh]

end Planar.OQ
