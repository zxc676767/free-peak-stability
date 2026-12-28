import TSLimitLower
import TSLimitUpper

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TS
open BP Dimension ND MT
variable {n : ℕ} {s a m x y z C : ℝ} {f : Space n → ℝ}


open TA TG
variable {u : ℕ → ℝ} {φ : ℕ → ℕ}

open Asymptotics

theorem Reg.limit (h : Reg u) :
    Tendsto (fun n => tau n (u n) * best n (u n)) atTop (𝓝 (Real.sqrt (Real.pi/8))) := by
  have e : Real.sqrt (Real.pi/8) = TG.K / 4 := by
    have hp := TG.K_pos
    have he : TG.K ^ 2 = 2 * Real.pi := by rw [TG.K_eq, Real.sq_sqrt (by positivity)]
    exact (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by nlinarith)
  rw [e]
  exact tendsto_order.mpr ⟨fun _ => h.lower,fun _ => h.upper⟩

/-- High-dimensional sharp constant, with no rate assumption besides the two
limits. In particular, admissibility is only required eventually. -/
theorem asymptotic (hs : Tendsto u atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*u n)) atTop atTop) :
    Tendsto (fun n => Real.sqrt (Ref.sigma2 n (u n))*best n (u n))
      atTop (𝓝 (Real.sqrt (Real.pi/8))) ∧
    (fun n => best n (u n)) ~[atTop]
      (fun n : ℕ => Real.sqrt (Real.pi*(1+(n:ℝ)*u n)/(8*(n:ℝ)))) := by
  have h : Reg u := ⟨hs,hg⟩
  have hv := (variance_ratio hs hg).sqrt
  rw [Real.sqrt_one] at hv
  have he := hv.mul h.limit
  rw [one_mul] at he
  suffices hl : Tendsto (fun n => Real.sqrt (Ref.sigma2 n (u n))*best n (u n))
      atTop (𝓝 (Real.sqrt (Real.pi/8))) from ⟨hl,final_scaling hs hg hl⟩
  apply he.congr'
  filter_upwards [h.good] with n hn
  rw [Real.sqrt_div' _ (scale_pos hn.1 hn.2).le,← tau,← mul_assoc,
    div_mul_cancel₀ _ (tau_pos hn.1 hn.2).ne']

end Planar.TS
