import BDHBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDH
open Dimension HG
variable {n : ℕ} {r u A B : ℝ}

variable {U W V : ℝ → Set (Space (n+1))}

/-- Replacing the pulled body by a first-order equivalent one preserves
both directed errors after returning to physical coordinates. -/
theorem transfer (hu : 0<u)
    (hc : ∀ᶠ d in 𝓝[>] (0:ℝ), IsCompact (U d) ∧ IsCompact (W d) ∧ IsCompact (V d))
    (hv : Tendsto (fun d => delta (U d) (V d)/d) (𝓝[>] (0:ℝ)) (𝓝 0))
    (ha : Tendsto (fun d => volume.real (V d \ W d)/d) (𝓝[>] (0:ℝ)) (𝓝 A))
    (hb : Tendsto (fun d => volume.real (W d \ V d)/d) (𝓝[>] (0:ℝ)) (𝓝 B))
    (x : Space (n+1)) (β : ℝ) :
    Tendsto (fun d => volume.real
      (BL.shell (U d) (d • x) (u+β*d) \ BDD.shell (W d) (d • x) (u+β*d))/d)
      (𝓝[>] (0:ℝ)) (𝓝 (u^(n+1)*A)) ∧
    Tendsto (fun d => volume.real
      (BDD.shell (W d) (d • x) (u+β*d) \ BL.shell (U d) (d • x) (u+β*d))/d)
      (𝓝[>] (0:ℝ)) (𝓝 (u^(n+1)*B)) := by
  have h₁ : Tendsto (fun d => volume.real (U d \ W d)/d) (𝓝[>] (0:ℝ)) (𝓝 A) :=
    replace hv ha (hc.mono fun _ hd => (stability hd.1 hd.2.2 hd.2.1).1)
  have h₂ : Tendsto (fun d => volume.real (W d \ U d)/d) (𝓝[>] (0:ℝ)) (𝓝 B) :=
    replace hv hb (hc.mono fun _ hd => (stability hd.1 hd.2.2 hd.2.1).2)
  have hr : Tendsto (fun d => u+β*d) (𝓝[>] (0:ℝ)) (𝓝 u) := by
    have h : Continuous (fun d : ℝ => u+β*d) := by fun_prop
    simpa only [mul_zero,add_zero] using (h.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  constructor
  · apply ((hr.pow (n+1)).mul h₁).congr'
    filter_upwards [hr.eventually_const_lt hu] with d hd
    rw [BDD.shell_pos _ _ hd,←shell_diff _ _ _ hd,BL.shell_vol _ _ hd.le,mul_div_assoc]
  apply ((hr.pow (n+1)).mul h₂).congr'
  filter_upwards [hr.eventually_const_lt hu] with d hd
  rw [BDD.shell_pos _ _ hd,←shell_diff _ _ _ hd,BL.shell_vol _ _ hd.le,mul_div_assoc]

end Planar.BDH
