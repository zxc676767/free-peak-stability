import OPExpose
import OPStable
import OPStrict
import OPFacet
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {Y : Space n → Space n} {S : Set (Space n)} {t : ℝ}
  {P : Space n → Dual n}


/-- Contraction toward the point exposed by a second functional
inside the current supporting face, without any uniform smoothness
or strict convexity of K. -/
theorem exposed_plan (hK : IsCompact K) (hn : K.Nonempty)
    (hs : MeasurableSet S) (hY : Measurable Y) (hP : Measurable P)
    (h : ∀ x∈S, ∀ y∈S, 0≤(P x-P y) (x-y)) {b : Dual n}
    (he : ∀ᵐ x ∂volume.restrict S, Exposed K (P x) b (Y x))
    (ht : 0≤t) (ht' : t<1) {H : Set (Space n)} (hm : MeasurableSet H)
    (hh : ∀ s∈Icc (0:ℝ) t, ∀ᵐ x ∂volume.restrict S, flow Y s x ∈ H) :
    Plan (volume.restrict S)
      (ENNReal.ofReal (((1-t)^n)⁻¹) • volume.restrict H)
      id (flow Y t) := by
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have hp (j) : 0 < ε j := by unfold ε;positivity
  choose Z hZ hm' hz using fun j => net hK hn (hp j) hP h b
  refine limit_plan hs hY hZ ?_ ht ht' hm hh
  filter_upwards [he] with x hx
  exact net_limit hK hp tendsto_one_div_add_atTop_nhds_zero_nat
    (fun j => hm' j x) (fun j => hz j x (Y x) hx.1) hx

/-- Geometric invariance of the limit under every straight interpolation
with bounded compression joining points with the same limiting normal. -/
theorem invariant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ν : Measure (Space n)} [IsFiniteMeasure ν]
    {A B C : ℕ → Set (Space n)} {δ : ℕ → ℝ} {Q : ℕ → Space n → Dual n}
    {r R a : ℝ} {X Y : Ω → Space n} {W : Space n → ℝ}
    (h : Plan μ ν X Y) (hr : 0<r) (hR : 0<R) (ha : 0<a) (hD : 0≤D)
    (hx : ∀ᵐ x ∂ν, a≤‖x‖ ∧ ‖x‖≤R)
    (hδ : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hp : ∀ j, Pair (A j) (B j) (C j))
    (hb : ∀ j, closedBall 0 r ⊆ C j)
    (h₁ : ∀ j, A j ⊆ closedBall 0 R) (h₂ : ∀ j, B j ⊆ closedBall 0 R)
    (hm : ∀ j, AEMeasurable (Q j) ν)
    (hu : ∀ j, ∀ᵐ x ∂ν, Touch (C j) x (Q j x))
    (hg : ∀ᵐ x ∂ν, Tendsto (fun j => Q j x) atTop (𝓝 (P x)))
    (he : ∀ j, (∫ x, loss (A j) (B j) (C j) x ∂ν) ≤ D*(δ j)^2)
    (hw : Integrable W ν)
    (hv : Tendsto (fun j => ∫ x, |speed (A j) (δ j) (Q j) x-W x| ∂ν)
      atTop (𝓝 0)) (heq : ∀ᵐ ω ∂μ, P (X ω)=P (Y ω)) :
    ∀ᵐ ω ∂μ, W (X ω)=W (Y ω) := by
  have hn (j) : ∀ᵐ x ∂ν, ‖Q j x‖ ≤ 2/r :=
    (hu j).mono fun _ h => contact_norm (hp j).c hr (hb j) h
  obtain ⟨hd,hd'⟩ := h.normal_limit (hx.mono fun _ hy => hy.2) hm hn (by
    filter_upwards [h.apply_first hg,h.apply_last hg,heq] with ω hu' hv' hω
    simpa only [hω,sub_self] using hv'.sub hu')
  exact h.identify hD (div_pos hR ha).le hδ ht hp
    (fun j => hx.mono fun _ hy => reach_bound (hp j).a (hp j).a0 (h₁ j) ha hy.1)
    (fun j => hx.mono fun _ hy => reach_bound (hp j).b (hp j).b0 (h₂ j) ha hy.1)
    hu (fun j => loss_int (hp j) (hu j)) he hd hd'
    (fun j => speed_int (hp j) (hδ j) (hm j) (hu j)) hw hv

end Planar.OP
