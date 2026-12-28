import QPBase
import QLMoment

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QL

private def Value (f : ℝ → ℝ) (v : ℝ) :=
  Integrable f CX.noise ∧ (∫ e, f e ∂CX.noise) = v

private theorem Value.add {f g : ℝ → ℝ} {u v : ℝ} (hf : Value f u) (hg : Value g v) :
    Value (fun e => f e + g e) (u+v) :=
  ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

private theorem scaled (c : ℝ) (p : ℕ) :
    Value (fun e => c*term 0 p e) (c/(1+(p:ℝ)/2)) := by
  refine ⟨(term_int 0 p).const_mul _,?_⟩
  rw [integral_const_mul,term_val]
  simp [div_eq_mul_inv]

theorem center_latent :
    QP.Moments CX.noise (fun e => latent e + 1/3) (1/18) (-1/135) := by
  have h₁ : Value (fun e => latent e + 1/3) 0 := by
    convert (scaled 1 1).add (scaled (-2/3) 0) using 1
    · funext e;unfold latent term;ring
    norm_num
  have h₂ : Value (fun e => (latent e + 1/3)^2) (1/18) := by
    convert ((scaled 1 2).add (scaled (-4/3) 1)).add (scaled (4/9) 0) using 1
    · funext e;unfold latent term;ring
    norm_num
  have h₃ : Value (fun e => (latent e + 1/3)^3) (-1/135) := by
    convert ((scaled 1 3).add (scaled (-2) 2)).add
      ((scaled (4/3) 1).add (scaled (-8/27) 0)) using 1
    · funext e;unfold latent term;ring
    norm_num
  exact ⟨by unfold latent;fun_prop,h₁.1,h₂.1,h₃.1,h₁.2,h₂.2,h₃.2⟩

end Planar.QL
