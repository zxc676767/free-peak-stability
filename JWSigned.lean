import JWSwap

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
def signTerm (n : ℕ) (c z r : ℝ) := R n r * (1-2*cdf n (z/r)-c)

theorem sign_id (n : ℕ) (c z : ℝ) :
    signTerm n c z = fun r => (1-c)*R n r - 2*(R n r*cdf n (z/r)) := by
  ext r
  unfold signTerm
  ring

theorem sign_int (n : ℕ) (c z : ℝ) : Integrable (signTerm n c z) unit := by
  rw [sign_id]
  exact ((R_int _).const_mul _).sub ((cdf_int _ _ _).const_mul _)

theorem sign_mean {n : ℕ} (hn : 0 < n) (c z : ℝ) :
    (∫ r, signTerm n c z r ∂unit) = 1-2*weighted n z-c := by
  rw [sign_id,integral_sub ((R_int n).const_mul _) ((cdf_int n n z).const_mul _),
    integral_const_mul,integral_const_mul,R_mass hn,cdf_swap]
  ring

theorem sign_means (hz : 0 < z) (tz : tail2 z = 1-(-c)) :
    (∫ r, signTerm 2 c z r ∂unit) = -mass2 z ∧ (∫ r, signTerm 3 c z r ∂unit) = 0 := by
  have ⟨h1,h2⟩ := quantile2 hz tz
  rw [sign_mean (by decide : 0 < 2),sign_mean (by decide : 0 < 3),
    (product_laws hz).1,(product_laws hz).2]
  constructor <;> linarith
end Planar.JW
