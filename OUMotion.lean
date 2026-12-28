import OUQuadratic
import NIFamily
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OU
open Dimension NI ND NP NJ OQ ON
variable {n m : ℕ} {A B K D : Set (Space n)} {p : Dual n}
  {X Y Z W : Set (Space (m+2))} {x t a b τ r c : ℝ}

open ND Ref
variable {s : ℝ}

theorem support_cell (hk : PR.Solid K) :
    NI.cell (fun p : Dual n => p) (supVal K)=K := by
  ext y
  constructor
  · intro hy
    by_contra hz
    obtain ⟨p,c,hp,hc⟩ := geometric_hahn_banach_closed_point hk.convex hk.compact.isClosed hz
    obtain ⟨z,hz',he,_⟩ := sup_bound hk p
    exact not_lt.mpr ((hy p).trans_eq he) ((hp z hz').trans hc)
  intro hy p
  exact sup_mem hk hy p

/-- Exact motion on all supporting functionals, so no polyhedral
approximation or finite normal fan is imposed. -/
theorem full_motion (hk : PR.Solid K) (hd : PR.Solid D)
    (hk₀ : 0∈K) (hd₀ : 0∈D) :
    ∃ M : Motion n (Dual n), NI.cell M.L M.h=K ∧ NI.cell M.L M.w=D ∧
      ∀ τ>0, ∀ t≥0, M.body τ t=t • K+τ • D := by
  have hp (A : Set (Space n)) (ha : PR.Solid A) (hz : 0∈A) (p : Dual n) :
      0≤supVal A p := by simpa only [map_zero] using sup_mem ha hz p
  have he (τ : ℝ) (hτ : 0<τ) (t : ℝ) (ht : 0≤t) :
      NI.cell (fun p : Dual n => p) (t • supVal K + τ • supVal D)=t • K+τ • D := by
    have hu : t • supVal K + τ • supVal D=supVal (t • K + τ • D) := by
      ext p
      exact (layer_support hk hd ht hτ p).symm
    rw [hu,support_cell (solid_mix hk hd t hτ)]
  have hf : Fits (fun p : Dual n => p) (supVal K) (supVal D) := by
    intro τ hτ
    rw [support_cell hk,support_cell hd]
    simpa only [one_smul] using he τ hτ 1 zero_le_one
  let M : Motion n (Dual n) :=
    ⟨fun p => p,supVal K,supVal D,hp K hk hk₀,hp D hd hd₀,
      by rw [support_cell hk]; exact hk,by rw [support_cell hd];exact hd.compact,hf⟩
  exact ⟨M,support_cell hk,support_cell hd,he⟩

end Planar.OU