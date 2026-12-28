import OPTransfer
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}
open NJ
local notation "Ipos" => Ioi (0:ℝ)
variable [Nontrivial (Space n)]

variable {A B C : ℕ → Set (Space n)} {δ : ℕ → ℝ} {W : Edge n}

/-- Moving-normal factorization in every positive dimension. The limiting
body is arbitrary. Its faces need not be exposed points or facets. The normal
map is measured in the moving bodies and no convergence on the limiting
normal fibers is assumed. -/
theorem factorization (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hr : 0<r) (hR : 0<R) (hD : 0≤D) (hK : K ⊆ closedBall 0 R)
    (hδ : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hp : ∀ j, Pair (A j) (B j) (C j))
    (hb : ∀ j, closedBall 0 r ⊆ C j)
    (h₁ : ∀ j, A j ⊆ closedBall 0 R) (h₂ : ∀ j, B j ⊆ closedBall 0 R)
    (hd : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0))
    (he : ∀ j, (∫ ω : Dir n, loss (A j) (B j) (C j) ω.1 ∂σ n) ≤ D*(δ j)^2)
    (hv : Tendsto (fun j => ∫ ω,
      |(supVal (A j) (nu (C j) 0 ω)-1)/δ j - nu K 0 ω (W ω)| ∂σ n) atTop (𝓝 0)) :
    Factored K 0 W := by
  obtain ⟨c,hc,hm⟩ := lift_bound hR (shell_compact hk h₀).measurableSet
    (show shell K ⊆ closedBall 0 R from fun _ hx => hK hx.1)
  have hu := sphere_target hk h₀ W
  have hP := lift_meas (meas_nu hk h₀)
  have hW := lift_meas hu.aemeasurable
  let Q := fun j => nu (C j) 0 ∘ dir
  apply (factor_iff hk h₀).mpr
  refine angular_fibre hk h₀ hP.ae_eq_mk hW.ae_eq_mk ?_
  refine physical (Q:=Q) hk h₀ hP.measurable_mk hW.measurable_mk ?_ hr hR
    (mul_nonneg ENNReal.toReal_nonneg hD) hK hδ ht hp hb h₁ h₂
    (fun j => (lift_meas (meas_nu (hp j).c (hp j).c0)).restrict) ?_ ?_
    (fun j => loss_lift hc hm (hp j) (he j)) ?_ ?_
  · apply ae_restrict_of_ae
    filter_upwards [unique_lift hk h₀,hP.ae_eq_mk] with x hx hx'
    rwa [← hx']
  · intro j
    exact ae_restrict_of_ae ((unique_lift (hp j).c (hp j).c0).mono fun _ h => h.1)
  · apply ae_restrict_of_ae
    filter_upwards [tendsto_lift hk h₀ (fun j => (hp j).c) (fun j => (hp j).c0) hd,
      hP.ae_eq_mk] with x hx hx'
    rwa [← hx']
  · exact Integrable.congr (lift_int hc hm hu) (ae_restrict_of_ae hW.ae_eq_mk)
  have ht' := hv.const_mul c.toReal
  rw [mul_zero] at ht'
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ ht'
  intro j
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (lift_le hc hm ((sphere_speed (hp j) (hδ j)).sub hu).abs
      (Eventually.of_forall fun _ => abs_nonneg _))
  filter_upwards [ae_restrict_of_ae hW.ae_eq_mk] with x hx
  rw [← hx]
  rfl

end Planar.OP
