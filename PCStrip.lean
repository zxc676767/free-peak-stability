import NNStrip
import OULayers
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NI NN
/-- Expose a copy of the same facet inside the larger body. -/
def Cap (L : ι → Dual n) (h : ι → ℝ) (i : ι) (A : Set (Space n))
    (l R a : ℝ) :=
  (∀ y∈A, L i y≤a) ∧
    ∃ (z : Space n) (r : ℝ), l≤r ∧ r≤R ∧ shell (cell L h) z r⊆A ∧
      a=L i z+r*h i

theorem crop (ha : IsCompact A) (hr : 0<r) (hu : shell K z r⊆A) :
    r^n * delta K (K∩(fun y => z+r • y) ⁻¹' B) ≤ delta A B := by
  have hi : shell (K \ (K∩(fun y => z+r • y) ⁻¹' B)) z r ⊆ A \ B := by
    rintro _ ⟨y,⟨hy,hy'⟩,rfl⟩
    exact ⟨hu ⟨y,hy,rfl⟩,fun hh => hy' ⟨hy,hh⟩⟩
  have hf : volume (A \ B)≠⊤ := ((measure_mono diff_subset).trans_lt ha.measure_lt_top).ne
  have hv := measureReal_mono hi hf
  rw [shell_vol _ _ hr.le] at hv
  rw [delta,diff_eq_empty.mpr inter_subset_left,measureReal_empty,add_zero]
  exact hv.trans (le_add_of_nonneg_right measureReal_nonneg)

variable [Fintype ι] {P : ι → Dual (m+1)} {u₀ : Space (m+1)}

theorem face_bound (hk : IsCompact (cell P h)) (hp : ∀ j, P j u₀<h j)
    (hi : Facet P h i) (hl : 0<l) (hr : 0<R) (he : 0<e) :
    ∃ c>0, ∀ᶠ τ in 𝓝[>] (0:ℝ),
      ∀ (A B : Set (Space (m+1))) (a b : ℝ), IsCompact A →
        Cap P h i A l R a → (∀ y∈B, P i y≤b) → τ*e≤a-b →
        τ*c≤delta A B := by
  have hn : P i≠0 := by
    obtain ⟨x,hx,_⟩ := hi
    intro hh
    have hv := hp i
    rw [hh] at hv hx
    exact (lt_irrefl _) (hv.trans_eq hx.symm)
  obtain ⟨F⟩ := frame_exists hn
  have harea := area_pos F hk hi
  let d := (e/R*F.area h)/2
  have hd : 0<d := by unfold d; positivity
  refine ⟨l^(m+1)*d,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,separated F hk hp hi 0 (div_pos he hr)]
    with τ hτ hsep A B a b ha hA hB hgap
  have ht : 0<τ := hτ
  obtain ⟨_,z,r,hr₁,hr₂,hu,hz⟩ := hA
  let V := cell P h∩(fun y => z+r • y) ⁻¹' B
  have hr' := hl.trans_le hr₁
  have hv : ∀ y∈V, P i y≤P i 0+h i+τ*((0:ι → ℝ) i-e/R) := by
    intro y hy
    have hy' := hB (z+r • y) hy.2
    rw [map_add,map_smul,smul_eq_mul] at hy'
    rw [map_zero,Pi.zero_apply,zero_add,zero_sub]
    apply le_of_mul_le_mul_left _ hr'
    have hv := mul_le_mul_of_nonneg_right hr₂ (show 0≤τ*(e/R) by positivity)
    rw [mul_left_comm R τ,mul_div_cancel₀ _ hr.ne'] at hv
    linarith only [hv,hgap,hz,hy']
  have hh := hsep 0 V hv
  rw [smul_zero,add_zero,show shell (cell P h) 0 1=cell P h by simp [shell]] at hh
  have hq : d*τ≤delta (cell P h) V := (lt_div_iff₀ ht).mp hh |>.le
  refine le_trans ?_ (crop ha hr' hu)
  rw [mul_left_comm τ,mul_comm τ d]
  exact mul_le_mul (pow_le_pow_left₀ hl.le hr₁ _) hq (mul_pos hd ht).le (pow_nonneg hr'.le _)

end Planar.PC