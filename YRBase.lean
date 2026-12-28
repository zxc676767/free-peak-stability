import QCMotion

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YR
open Dimension NP NJ OP OQ BL
variable {n : ℕ} {U V : ℕ → Dir n → ℝ} {F G : Dir n → ℝ} {a : ℕ → ℝ} {b : ℝ}

/-- Keep eventual integrability explicit to avoid using the default value
of the Bochner integral for nonintegrable functions. -/
structure Strong (U : ℕ → Dir n → ℝ) (F : Dir n → ℝ) : Prop where
  seq : ∀ᶠ j in atTop, Integrable (U j) (σ n)
  lim : Integrable F (σ n)
  error : Tendsto (fun j => ∫ ω, |U j ω-F ω| ∂σ n) atTop (𝓝 0)

theorem Strong.congr (h : Strong U F) (hu : ∀ᶠ j in atTop, ∀ ω, U j ω=V j ω)
    (hf : ∀ ω, F ω=G ω) : Strong V G := by
  obtain rfl := funext hf
  refine ⟨?_,h.lim,h.error.congr' ?_⟩
  · filter_upwards [h.seq,hu] with j hj he
    rwa [←funext he]
  filter_upwards [hu] with j hj
  rw [←funext hj]

theorem Strong.sub (h : Strong U F) (g : Strong V G) :
    Strong (fun j ω => U j ω-V j ω) (fun ω => F ω-G ω) := by
  refine ⟨(h.seq.and g.seq).mono (fun j hj => hj.1.sub hj.2),h.lim.sub g.lim,?_⟩
  have ht := h.error.add g.error
  rw [zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ ht
  filter_upwards [h.seq,g.seq] with j hj gj
  have hi : Integrable (fun ω => |U j ω-F ω|) (σ n) := (hj.sub h.lim).abs
  have gi : Integrable (fun ω => |V j ω-G ω|) (σ n) := (gj.sub g.lim).abs
  rw [←integral_add hi gi]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hi.add gi) ?_
  filter_upwards with ω
  rw [show U j ω-V j ω-(F ω-G ω)=U j ω-F ω-(V j ω-G ω) by ring]
  exact abs_sub .. 

theorem Strong.scale (h : Strong U F) (ha : Tendsto a atTop (𝓝 b)) :
    Strong (fun j ω => a j * U j ω) (fun ω => b*F ω) := by
  refine ⟨h.seq.mono (fun _ hj => hj.const_mul _),h.lim.const_mul _,?_⟩
  have ht := (ha.abs.mul h.error).add
    ((ha.sub_const b).abs.mul_const (∫ ω, |F ω| ∂σ n))
  rw [mul_zero,sub_self,abs_zero,zero_mul,zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ ht
  filter_upwards [h.seq] with j hj
  have hi : Integrable (fun ω => |a j| * |U j ω-F ω|) (σ n) :=
    (hj.sub h.lim).abs.const_mul _
  have gi : Integrable (fun ω => |a j-b| * |F ω|) (σ n) := h.lim.abs.const_mul _
  rw [←integral_const_mul,←integral_const_mul,←integral_add hi gi]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hi.add gi) ?_
  filter_upwards with ω
  rw [show a j*U j ω-b*F ω=a j*(U j ω-F ω)+(a j-b)*F ω by ring,←abs_mul,←abs_mul]
  exact abs_add_le .. 

end Planar.YR
