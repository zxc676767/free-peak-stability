import OPBounds
import OPBasePlan
import OPContact
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}

open LJ
variable {A B C : ℕ → Set (Space n)} {δ : ℕ → ℝ} {P : ℕ → Space n → Dual n}
  {r R : ℝ} {S : Base n} {W : Space n → ℝ}

/-- Over any compact convex block away from the origin on which the
limiting gauge is linear, the limiting support speed is constant.
No uniform regularity of the moving normal maps is assumed. -/
theorem facet (hs : 0∉S.carrier) (hr : 0<r) (hR : 0<R) (hD : 0≤D)
    (hδ : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hp : ∀ j, Pair (A j) (B j) (C j))
    (hb : ∀ j, closedBall 0 r ⊆ C j)
    (ha : ∀ j, A j ⊆ closedBall 0 R) (hc : ∀ j, B j ⊆ closedBall 0 R)
    (hm : ∀ j, AEMeasurable (P j) (region S))
    (hu : ∀ j, ∀ᵐ x ∂region S, Touch (C j) x (P j x))
    (hg : ∀ y∈S.carrier, Tendsto (fun j => gauge (C j) y) atTop (𝓝 (p y)))
    (he : ∀ j, (∫ x, loss (A j) (B j) (C j) x ∂region S) ≤ D*(δ j)^2)
    (hw : Integrable W (region S))
    (hv : Tendsto (fun j => ∫ x, |speed (A j) (δ j) (P j) x-W x| ∂region S)
      atTop (𝓝 0)) :
    ∃ c, ∀ᵐ x ∂volume.restrict S.carrier, W x=c := by
  have hplan := base_plan S
  have hn (j) : ∀ᵐ x ∂region S, ‖P j x‖ ≤ 2/r :=
    (hu j).mono fun _ h => contact_norm (hp j).c hr (hb j) h
  have ha' : ∀ᵐ x ∂region S, Tendsto (fun j => P j x) atTop (𝓝 p) := by
    filter_upwards [region_int S,ae_all_iff.mpr hu,ae_all_iff.mpr hn] with x hx hu' hn'
    exact flat_point hx hp hu' hn' hg
  obtain ⟨M,hM⟩ := S.cp.exists_bound_of_continuousOn continuous_id'.continuousOn
  have hM' : ∀ᵐ x ∂region S, ‖x‖ ≤ M :=
    (region_int S).mono fun x hx => hM _ (interior_subset hx)
  obtain ⟨hd,hd'⟩ := hplan.normal_limit hM' hm hn (by
    filter_upwards [hplan.apply_first ha',hplan.apply_last ha'] with ω h₁ h₂
    simpa only [sub_self] using h₂.sub h₁)
  have hS : PR.Solid S.carrier := ⟨S.cp,S.cv,S.pos⟩
  obtain ⟨y,hy,hy'⟩ := S.cp.exists_isMinOn hS.nonempty continuous_norm.continuousOn
  have hy₀ : 0 < ‖y‖ := norm_pos_iff.mpr (fun e => hs (e ▸ hy))
  have hL : 0 ≤ R/‖y‖ := (div_pos hR hy₀).le
  haveI : IsFiniteMeasure (region S) := by
    constructor
    simp only [region,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact ENNReal.ofReal_lt_top
  refine region_const S (hplan.identify hD hL hδ ht hp ?_ ?_ hu
    (fun j => loss_int (hp j) (hu j)) he hd hd'
    (fun j => speed_int (hp j) (hδ j) (hm j) (hu j)) hw hv)
  · intro j
    filter_upwards [region_int S] with x hx
    exact reach_bound (hp j).a (hp j).a0 (ha j) hy₀ (hy' (interior_subset hx))
  intro j
  filter_upwards [region_int S] with x hx
  exact reach_bound (hp j).b (hp j).b0 (hc j) hy₀ (hy' (interior_subset hx))

end Planar.OP
