import NNStrip

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

open HG BL
variable [Fintype ι] {q : Space (n+1)} {f : ℝ → Space (n+1)}

theorem support_limit (hk : IsCompact (cell D h)) (hp : ∀ j, D j q<h j)
    (hi : Facet D h i) (F : Frame (D i))
    (hf : Tendsto (fun t => delta (shell (cell D h) (f t) 1) (cell D (h+t • d))/t)
      (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun t => D i (f t)/t) (𝓝[>] (0:ℝ)) (𝓝 (d i)) := by
  have ha := area_pos F hk hi
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let a := d i-b
    have ht : 0<a := sub_pos.mpr hb
    filter_upwards [self_mem_nhdsWithin,separated F hk hp hi d ht,
      hf.eventually_lt_const (half_pos (mul_pos ht ha))] with t hu hs hv
    by_contra! hz
    have h₁ := (div_le_iff₀ (show 0<t from hu)).mp hz
    have h₂ : ∀ x∈shell (cell D h) (f t) 1, D i x ≤ D i 0+h i+t*(d i-a) := by
      rintro _ ⟨x,hx,rfl⟩
      dsimp only
      rw [one_smul,map_add,map_zero]
      unfold a
      linarith only [hx i,h₁]
    have hh := hs 0 _ h₂
    rw [show shell (cell D (h+t • d)) 0 1 = cell D (h+t • d) by simp [shell]] at hh
    rw [delta_symm] at hh
    exact not_lt_of_ge hv.le hh
  intro b hb
  let a := b-d i
  have ht : 0<a := sub_pos.mpr hb
  filter_upwards [self_mem_nhdsWithin,separated F hk hp hi 0 ht,
    hf.eventually_lt_const (half_pos (mul_pos ht ha))] with t hu hs hv
  apply lt_of_not_ge
  intro hz
  have h₁ := (le_div_iff₀ (show 0<t from hu)).mp hz
  have h₂ : ∀ x∈cell D (h+t • d), D i x ≤ D i (f t)+h i+t*((0:ι → ℝ) i-a) := by
    intro x hx
    have h := hx i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
    rw [Pi.zero_apply]
    unfold a
    linarith only [h₁,h]
  have hh := hs _ _ h₂
  rw [smul_zero,add_zero] at hh
  exact not_lt_of_ge hv.le hh

theorem translation (hk : IsCompact (cell D h)) (hp : ∀ j, D j q<h j)
    (hi : ∀ i, Facet D h i)
    (hf : Tendsto (fun t => delta (shell (cell D h) (f t) 1) (cell D (h+t • d))/t)
      (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∃ z, ∀ i, d i=D i z := by
  let T : Space (n+1) →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => (D i).toLinearMap
  obtain ⟨F⟩ := frames hp hi
  have ht : Tendsto (fun t : ℝ => T (t⁻¹ • f t)) (𝓝[>] 0) (𝓝 d) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine (support_limit hk hp (hi i) (F i) hf).congr ?_
    intro t
    change D i (f t)/t = D i (t⁻¹ • f t)
    rw [map_smul,smul_eq_mul,inv_mul_eq_div]
  have hu := T.range.closed_of_finiteDimensional.mem_of_tendsto ht
    (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨z,hz⟩ := hu
  exact ⟨z,fun i => congrFun hz.symm i⟩

end Planar.NN
