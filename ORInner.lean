import OQConclusion
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension NI ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON

theorem inner_exact (hx : PR.Solid X) (hy : PR.Solid Y)
    (hu : 0<u) (hv : v<1) (ha : 0<a) (ht : t∈Ioo u v) :
    ∃ r∈Ioo u v, size X Y t=chord (size X Y) u v t+
      ((m+1:ℕ):ℝ)/2*(t-u)*(v-t)*size X Y r*a^2*energy X Y a r := by
  let P := path X Y
  have hi : Icc u v ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hu.le hv.le
  have hp (s) (hs : s∈Icc u v) : 0<P.eval s := pos hx hy (hi hs)
  have h₁ (s) (hs : s∈Icc u v) :
      HasDerivAt (ON.radius m P) (deriv (ON.radius m P) s) s :=
    (radius_diff m (hp s hs)).differentiableAt.hasDerivAt
  have h₂ (s) (hs : s∈Ioo u v) := radius_second m (hp s (Ioo_subset_Icc_self hs))
  obtain ⟨r,hr,he⟩ := ON.rolle ht h₁ h₂
  refine ⟨r,hr,?_⟩
  have hs := (ht.1.trans ht.2).le
  have hw (s) (h : s∈Icc u v) : size X Y s=ON.radius m P s := by
    rw [size,ON.radius,value hx hy (hi h)]
  rw [hw t (Ioo_subset_Icc_self ht),hw r (Ioo_subset_Icc_self hr),he,chord,chord,
    hw u ⟨le_rfl,hs⟩,hw v ⟨hs,le_rfl⟩,OQ.energy]
  dsimp only [P]
  field_simp
  ring

theorem inner_select (hx : PR.Solid X) (hy : PR.Solid Y)
    (hX : volume.real X=1) (hY : volume.real Y=1) (hu : 0<u) (hv : v<1)
    (ha : 0<a) (ht : t∈Ioo u v) :
    ∃ r∈Ioo u v, ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*(t-u)*(v-t)*energy X Y a r ≤
      excess X Y a t := by
  obtain ⟨r,hr,he⟩ := inner_exact hx hy hu hv ha ht
  have ht₀ := sub_pos.mpr ht.1
  have ht₁ := sub_pos.mpr ht.2
  have hi : Ioo u v ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hu.le hv.le
  have hh := above hx hy hX hY (hi ht)
  have hs := LW.growth (by omega : 0<m+2) zero_le_one hh
  rw [one_pow,one_pow,mul_one,show size X Y t^(m+2)=volume.real (ON.segment X Y t) from
    CX.rroot measureReal_nonneg (by omega)] at hs
  have hc : 1 ≤ chord (size X Y) u v t := by
    rw [chord,le_div_iff₀ (sub_pos.mpr (ht.1.trans ht.2))]
    linarith only [mul_le_mul_of_nonneg_left (above hx hy hX hY
      ⟨hu,(ht.1.trans ht.2).trans hv⟩) ht₁.le,
      mul_le_mul_of_nonneg_left (above hx hy hX hY
      ⟨hu.trans (ht.1.trans ht.2),hv⟩) ht₀.le]
  refine ⟨r,hr,(le_div_iff₀ (sq_pos_of_pos ha)).mpr (le_trans ?_ hs)⟩
  rw [he]
  have hp := nn hx hy a (hi hr)
  have h := mul_le_mul_of_nonneg_left (above hx hy hX hY (hi hr))
    (show 0≤((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*(t-u)*(v-t)*a^2*energy X Y a r by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left hc (by positivity : 0≤((m+2:ℕ):ℝ))]

end Planar.OR
