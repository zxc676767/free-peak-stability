import OUBase
import OUReparam
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OU
open Dimension NI ND NP NJ OQ ON
variable {n m : ℕ} {A B K D : Set (Space n)} {p : Dual n}
  {X Y Z W : Set (Space (m+2))} {x t a b τ r c : ℝ}

private theorem radial_cancel (N M c V l q : ℝ) (hn : 0<N) (hm : 0<M) (hv : 0<V) :
    ((l-(N*(c-1)*V+0*l))/(N*V))^2 -
    (2*(q+(N*M*(c-1)^2*V+2*M*(c-1)*0*l+0^2*q)-
      2*(N*M*((c-1)/2)^2*V+2*M*((c-1)/2)*(1/2)*l+(1/2)^2*q)))/(N*M*V)
      = (l/(N*V))^2-q/(N*M*V) := by
  field_simp
  ring

/-- The support direction h_Y − c h_X has the same quadratic energy
for every positive coefficient c. No regularity of the boundary is used. -/
theorem radial_energy (hx : PR.Solid X) (hy : PR.Solid Y) (hc : 0<c) :
    Q X (c • X) Y=ON.curvature m (path X Y) 0 := by
  have hs := solid_scaled hx hc
  have hs' := middle hs hy
  have h₁ := homothetic_path (s:=c-1) (r:=0) hx hy hs
    (by linarith) le_rfl (fun p => by rw [sup_scaled hx hc];ring)
  have h₂ := homothetic_path (s:=(c-1)/2) (r:=1/2) hx hy hs'
    (by linarith) (by norm_num) (fun p => by
      rw [OQ.mid,support hs hy (by constructor <;> norm_num),sup_scaled hx hc]
      ring)
  obtain ⟨h₃,h₄⟩ := reparam h₁.1 h₁.2
  have h₅ := (reparam h₂.1 h₂.2).2
  rw [Q,linear,quadratic,h₃,h₄,h₅,ON.curvature,ON.logSlope,OQ.start hx hy]
  exact radial_cancel _ _ _ _ _ _ (by positivity) (by positivity) hx.pos

theorem radial_invariant (hx : PR.Solid X) (hy : PR.Solid Y) (hc : 0<c) :
    Q X (c • X) Y=Q X X Y := by
  have hh := radial_energy hx hy zero_lt_one
  rw [one_smul] at hh
  exact (radial_energy hx hy hc).trans hh.symm

theorem layer_energy (hX : PR.Solid X) (hY : PR.Solid Y) (hx : x∈Ioo (0:ℝ) 1)
    (hk : Z=ON.segment X Y x) (hd : W=(1-x)⁻¹ • Y) :
    Q Z Z W=Q Z X Y := by
  subst Z W
  have hc := inv_pos.mpr (sub_pos.mpr hx.2)
  have hk := stable hX hY (Ioo_subset_Icc_self hx)
  exact (radial_invariant hk (solid_scaled hY hc) hc).symm.trans (chord_energy hX hY hx)

end Planar.OU