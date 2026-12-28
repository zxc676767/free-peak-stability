import NNPoly
import NNFirst

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

variable {q : Space (n+1)} {P : Polynomial ℝ}

/-- Strict inequalities at a given witness survive a small change of
the moving row offsets. -/
theorem strict_near [Finite ι] (hp : ∀ i, L i p<h i) (d : ι → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, L i p<(h+t • d) i := by
  refine eventually_all.mpr fun i => ?_
  have hu : Continuous (fun t : ℝ => h i+t*d i) := by fun_prop
  exact (hu.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto.eventually_const_lt
    (show L i p<h i+(0:ℝ)*d i by simpa using hp i)

theorem facet_near [Finite ι] (F : Frame (D i)) (hi : Facet D h i) (d : ι → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Facet D (h+t • d) i := by
  obtain ⟨x,hx⟩ := F.strict hi
  filter_upwards [strict_near hx (F.ht d)] with t ht
  rw [← F.linear] at ht
  refine ⟨F.e.symm ((h+t • d) i,x),F.eq_i ..,?_⟩
  intro j hj
  exact (F.eq_j ⟨j,hj⟩ _ _).trans_lt (lt_sub_iff_add_lt.mp (ht ⟨j,hj⟩))

variable [Fintype ι] (F : ∀ i, Frame (D i))

theorem coeff_one (hk : IsCompact (cell D h)) (hp : ∀ i, D i q<h i)
    (hi : ∀ i, Facet D h i)
    (hP : Local (fun t => volume.real (cell D (h+t • d))) P) :
    P.coeff 1=∑ i, d i*(F i).area h := by
  refine tendsto_nhds_unique (hP.limit.congr ?_) (first F hk hp hi d)
  intro t
  rw [zero_smul,add_zero]

theorem gradient (hk : IsCompact (cell D h)) (hp : ∀ i, D i q<h i)
    (hi : ∀ i, Facet D h i)
    (hP : Local (fun t => volume.real (cell D (h+t • d))) P) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), P.derivative.eval t=∑ i, d i*(F i).area (h+t • d) := by
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hP.2
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
    strict_near hp d,eventually_all.mpr (fun i => facet_near (F i) (hi i) d)] with t ht hu hp' hi'
  change 0<t at ht
  change t<δ at hu
  have h₀ (r : ℝ) (hr : 0<r) (hr' : r<δ) : P.eval r=volume.real (cell D (h+r • d)) :=
    hδ' ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr];exact hr',hr⟩
  have hw := ((P.hasDerivAt t).tendsto_slope_zero).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsWithin_mono _ fun t ht => (show 0<t from ht).ne')
  refine tendsto_nhds_unique (hw.congr' ?_) (first F (compact_any hk hp _) hp' hi' d)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hu))] with u h₁ h₂
  change 0<u at h₁
  change u<δ-t at h₂
  rw [h₀ t ht hu,h₀ _ (add_pos ht h₁) (by linarith),add_smul,←add_assoc,smul_eq_mul,inv_mul_eq_div]

end Planar.NN
