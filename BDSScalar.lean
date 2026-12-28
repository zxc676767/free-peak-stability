import BDSNorm
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BDS
open Ref XT YH ICZ BCL
variable {N : ℕ} {s c h r t u v d z : ℝ} {f g : ℝ → ℝ}


theorem plain_fee (hn : 1<N) (hs : 0<1+(N:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    Pay N s (fun X => |X-a N s c|) (price N s c-c*(a N s c-q N s)) := by
  have hi := fee_height_int (by omega) hs 1 (1*(a N s c-q N s))
  have he := fee_integral hs 1 (1*(a N s c-q N s))
  rw [fee_at (by omega) hs hc zero_le_one] at he
  simp only [one_mul,mul_one,sub_sub_sub_cancel_right] at hi he
  exact ⟨hi,he⟩

theorem star_fee (hn : 1<N) (hs : 0<1+(N:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    Pay N s (BBY.cone N (BBY.depth N s c)) (priceStar N s c-c*(aStar N s c-q N s)) := by
  obtain ⟨hi,he⟩ := BBY.cone_int hn hs (BBY.depth_pos hn hs hc)
  have hh := fee_at (by omega) (reduced_pos hn hs) hc (factor_pos hn hs).le
  rw [mul_sub,ICZ.mean_eq hn hs,←aStar,←priceStar] at hh
  rw [BBY.slope_depth hn hs,hh] at he
  exact ⟨hi,he⟩

theorem first (hn : 1<N) (hs : 0<1+(N:ℝ)*s) :
    Pay N s (fun X => X) (q N s) :=
  ⟨mean_int (by omega) hs,mean_integral (by omega) hs⟩

theorem constant (hs : 0<1+(N:ℝ)*s) (r : ℝ) :
    Pay N s (fun _ => r) r := by
  refine ⟨(w_int hs).mul_const r,?_⟩
  simp only [rate,integral_mul_const,XT.mass,mul_comm r]

end Planar.BDS
