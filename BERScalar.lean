import BENPair
import BEMCauchy
import BEABase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BER
open Dimension ND NP NJ OQ OP BEM
variable {m : ℕ} {K A B C D U V W X Y Z : Set (Space (m+2))} {p : Space (m+2)}
  {N R b z a τ M s c k r ε g e q : ℝ}


def gap (K X : Set (Space (m+2))) (τ : ℝ) :=
  ((m+2:ℕ):ℝ)*(lin K X/((m+2:ℕ):ℝ)-volume.real X)/τ^2

def cost (N R M r : ℝ) := 2*r*N*R*(2+M^2)

def remainder (N R M k r τ : ℝ) := 2*k*N*R*(2*M*N*r+τ*M^2)

theorem self_cost (hN : 0<N) (hR : 0<R) (hr : 0≤r) (ht : 0<τ)
    (ha : a=N*(z-b)/τ^2) (hz : BEH.Bounds N (τ*M) b z) :
    (2*r*(|z-1|+(τ*M)^2)*N/(1/R*τ))/τ ≤ cost N R M r * (1+a) := by
  have h₀ : 0≤a := by rw [ha]; exact div_nonneg (mul_nonneg hN.le hz.nonneg) (sq_nonneg _)
  have hh : |z-1|/τ^2 ≤ 2*a := by
    rw [ha,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hz.abs]) (sq_nonneg _)
  rw [show 2*r*(|z-1|+(τ*M)^2)*N/(1/R*τ)/τ =
    2*r*N*R*(|z-1|/τ^2+M^2) by field_simp;ring,cost,mul_assoc (2*r*N*R)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hh,mul_nonneg h₀ (sq_nonneg M)]) (by positivity)

theorem tail_cost (hN : 0<N) (hR : 0<R) (hk : 0≤k) (ht : 0<τ)
    (hg : τ*g=N*(z-b)) (hu : g≤M*N*r)
    (hz : BEH.Bounds N (τ*M) b z) :
    2*k*(|z-1|+(τ*M)^2)*N/(1/R*τ) ≤ remainder N R M k r τ := by
  have hh : |z-1|/τ ≤ 2*(M*N*r) :=
    (div_le_iff₀ ht).mpr (by linarith only [hz.abs,hg,mul_le_mul_of_nonneg_left hu ht.le])
  rw [show 2*k*(|z-1|+(τ*M)^2)*N/(1/R*τ)=
    2*k*N*R*(|z-1|/τ+τ*M^2) by field_simp;ring,remainder]
  exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity)

theorem radial (hk : PR.Solid K) (hx : PR.Solid X) : cross K X K=0 := by
  have hc : cross K K K=0 := by
    linarith only [BEM.diagonal hk hk,BEM.energy hk hk hk]
  linarith only [hc,BEM.diagonal hk hx,BEM.energy hk hk hx,flip K X K]

end Planar.BER
