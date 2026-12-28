import OPInterior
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
variable {ω : Dir n}

open JS LV
variable {w : Space n}

variable {X : Space n → Space n} {G : Set (Space n)} {M : ℝ}


variable {A B C : ℕ → Set (Space n)} {X Y : ℕ → Space n → Space n}
  {δ : ℕ → ℝ} {w : ℕ → Space n} {V : Velocity n} {W : Edge n}
  {P : ℕ → ℝ≥0} {D' : ℝ}
variable {G : ℕ → Set (Space n)}


/-- Interior points of the transport set with small displacement
eventually form a uniform net of the full midpoint body. -/
theorem available
    (h : ∀ j, Transport (A j) (C j) (X j) (Y j))
    (hg : ∀ j, Tight (B j) (C j) (G j) (Y j))
    (hδ : ∀ j, 0<δ j) (hd : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2)
    (hF : Family K C (fun j => scaled (X j) (w j) (δ j)) V P D')
    (ht : 0<t) :
    ∀ᶠ j in atTop, ∀ x∈C j, ∃ y∈G j, dist x y≤t ∧ ‖disp (X j) (w j) y‖ ≤ t := by
  let ε := t/3
  have hε : 0<ε := by unfold ε; positivity
  let U : interior K → Set (Space n) := fun x => ball x.1 ε
  have hcover : K ⊆ ⋃ i, U i := by
    intro x hx
    have h' : x ∈ closure (interior K) := by
      rw [hF.body.convex.closure_interior_eq_closure_of_nonempty_interior
        hF.body.interior_nonempty,hF.body.compact.isClosed.closure_eq]
      exact hx
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp h' ε hε
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball.mpr hxy⟩
  obtain ⟨I,hI⟩ := hF.body.compact.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  have hi : ∀ᶠ j in atTop, ∀ i∈(I : Set (interior K)),
      ∃ y∈G j, dist i.1 y≤ε ∧ ‖disp (X j) (w j) y‖ ≤ ε := by
    refine (eventually_all_finite I.finite_toSet).mpr fun i _ => ?_
    exact interior_points h hg hδ hd he hF i.2 hε
  filter_upwards [hi,hF.hd.eventually_lt_const hε] with j hj hj'
  intro x hx
  have hf := hausdorffEdist_ne_top_of_nonempty_of_bounded hF.body.nonempty (hF.solid j).nonempty
    hF.body.compact.isBounded (hF.solid j).compact.isBounded
  obtain ⟨v,hv,hxv⟩ := exists_dist_lt_of_hausdorffDist_lt' hx hj' hf
  obtain ⟨i,hi,hiv⟩ := mem_iUnion₂.mp (hI hv)
  have hv' : dist v i.1<ε := mem_ball.mp hiv
  obtain ⟨y,hy,hiy,hhy⟩ := hj i hi
  refine ⟨y,hy,?_,hhy.trans (by unfold ε;linarith)⟩
  have h₁ := dist_triangle x v i.1
  have h₂ := dist_triangle x i.1 y
  have h₃ := dist_comm x v
  unfold ε at *
  linarith

end Planar.OP
