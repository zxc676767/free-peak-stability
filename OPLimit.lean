import OPAverage
import OPMesh
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure (Space n)}
  {X Y : Ω → Space n} {P : Space n → Dual n} {N k : ℕ}


variable {A B C : ℕ → Set (Space n)} {δ : ℕ → ℝ} {P : ℕ → Space n → Dual n}
  {W : Space n → ℝ}

theorem Plan.first (h : Plan μ ν X Y) : Measurable X ∧ μ.map X ≤ ν := by
  have he : atTime X Y 0 = X := by ext; simp [atTime,line]
  exact he ▸ (show Measurable (atTime X Y 0) ∧ μ.map (atTime X Y 0) ≤ ν from
    ⟨h.meas _,h.bound 0 ⟨le_rfl,zero_le_one⟩⟩)

theorem Plan.last (h : Plan μ ν X Y) : Measurable Y ∧ μ.map Y ≤ ν := by
  have he : atTime X Y 1 = Y := by ext; simp [atTime,line]
  exact he ▸ (show Measurable (atTime X Y 1) ∧ μ.map (atTime X Y 1) ≤ ν from
    ⟨h.meas _,h.bound 1 ⟨zero_le_one,le_rfl⟩⟩)

theorem Plan.transfer (h : Plan μ ν X Y) {f : Space n → ℝ}
    (hw : Integrable W ν) (hf : Integrable f ν) :
    (∫ ω, delta W X Y ω ∂μ) ≤ 2*(∫ x, |f x-W x| ∂ν) + (∫ ω, delta f X Y ω ∂μ) := by
  let e := fun x => |f x-W x|
  have he : Integrable e ν := (hf.sub hw).abs
  have ha (T : Ω → Space n) (ht : Measurable T ∧ μ.map T ≤ ν) :
      Integrable (e ∘ T) μ ∧ (∫ ω, (e ∘ T) ω ∂μ) ≤ ∫ x, e x ∂ν := by
    refine ⟨(he.mono_measure ht.2).comp_measurable ht.1,?_⟩
    rw [show (∫ ω, (e ∘ T) ω ∂μ) = ∫ x, e x ∂μ.map T from
      (integral_map ht.1.aemeasurable (he.mono_measure ht.2).1).symm]
    exact integral_mono_measure ht.2 (Eventually.of_forall fun _ => abs_nonneg _) he
  obtain ⟨hx,hx'⟩ := ha X h.first
  obtain ⟨hy,hy'⟩ := ha Y h.last
  have hi : Integrable (delta f X Y) μ :=
    (((hf.mono_measure h.last.2).comp_measurable h.last.1).sub
      ((hf.mono_measure h.first.2).comp_measurable h.first.1)).abs
  have hm := integral_mono_of_nonneg (f:=delta W X Y)
    (Eventually.of_forall fun _ => abs_nonneg _) ((hx.add hy).add hi) (Eventually.of_forall fun ω => ?_)
  · simp only [Pi.add_apply] at hm
    rw [integral_add (f:=fun ω => (e ∘ X) ω + (e ∘ Y) ω) (hx.add hy) hi,
      integral_add hx hy] at hm
    unfold e at *
    linarith only [hm,hx',hy']
  change |W (Y ω)-W (X ω)| ≤ |f (X ω)-W (X ω)| + |f (Y ω)-W (Y ω)| +
    |f (Y ω)-f (X ω)|
  linarith only [abs_sub_le (W (Y ω)) (f (Y ω)) (W (X ω)),
    abs_sub_le (f (Y ω)) (f (X ω)) (W (X ω)),abs_sub_comm (W (Y ω)) (f (Y ω))]

/-- A bounded-compression interpolation joining contacts of asymptotically
equal normals forces the limiting normal velocity to agree. -/
theorem Plan.identify (h : Plan μ ν X Y) (hD : 0≤D) (hL : 0≤L)
    (hδ : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hp : ∀ j, Pair (A j) (B j) (C j))
    (ha : ∀ j, ∀ᵐ x ∂ν, reach (A j) x ≤ L)
    (hb : ∀ j, ∀ᵐ x ∂ν, reach (B j) x ≤ L)
    (hs : ∀ j, ∀ᵐ x ∂ν, Touch (C j) x (P j x))
    (hi : ∀ j, Integrable (loss (A j) (B j) (C j)) ν)
    (he : ∀ j, (∫ x, loss (A j) (B j) (C j) x ∂ν) ≤ D*(δ j)^2)
    (hd : ∀ j, Integrable (angular (P j) X Y) μ)
    (hu : Tendsto (fun j => ∫ ω, angular (P j) X Y ω ∂μ) atTop (𝓝 0))
    (hf : ∀ j, Integrable (speed (A j) (δ j) (P j)) ν)
    (hw : Integrable W ν)
    (hv : Tendsto (fun j => ∫ x, |speed (A j) (δ j) (P j) x-W x| ∂ν) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, W (X ω) = W (Y ω) := by
  have hg := (hv.const_mul 2).add
    ((hu.abs.sqrt.const_mul (D+L)).add (ht.const_mul (2*D)))
  simp only [mul_zero,abs_zero,Real.sqrt_zero,add_zero] at hg
  have hh : (∫ ω, delta W X Y ω ∂μ) ≤ 0 := by
    refine ge_of_tendsto hg (Eventually.of_forall fun j => ?_)
    obtain ⟨N,hN,hb'⟩ := mesh (b:=∫ ω, angular (P j) X Y ω ∂μ) (hδ j) hD hL (he j)
    exact (h.transfer hw (hf j)).trans (add_le_add le_rfl
      ((h.average hN (hp j) (hδ j) (ha j) (hb j) (hs j) (hi j) (hd j)).trans hb'))
  have hj : Integrable (delta W X Y) μ :=
    (((hw.mono_measure h.last.2).comp_measurable h.last.1).sub
      ((hw.mono_measure h.first.2).comp_measurable h.first.1)).abs
  have hn (ω) : 0 ≤ delta W X Y ω := abs_nonneg _
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hj).mp
    (le_antisymm hh (integral_nonneg hn))] with ω hω
  exact (sub_eq_zero.mp (abs_eq_zero.mp hω)).symm

end Planar.OP
