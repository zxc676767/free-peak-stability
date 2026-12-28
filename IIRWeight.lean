import IACRecovery
import IBGResult
import ICXResult
import ORWeighted
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IIR
open Dimension ND NP NJ OP OQ BL HG QA KY IAC
variable {n : ℕ} {C U K : Set (Space n)} {p : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F A B G : Dir n → ℝ} {ω : Dir n} {D E : Dual n → ℝ}


theorem bounded (hk : PR.Solid K) (hi : 0∈interior K) :
    ∃ M>0, ∀ ω, power K ω≤M := by
  have h : OQ.Near K (fun _ => K) := by simp [OQ.Near]
  obtain ⟨M,hM,hb⟩ := OR.bound_power hk (fun _ => hk) h (Eventually.of_forall fun _ => hi)
  obtain ⟨_,hj⟩ := hb.exists
  exact ⟨M,hM,hj⟩

theorem weighted (hk : PR.Solid K) (hi : 0∈interior K) (hf : Integrable F (σ n)) :
    Integrable (fun ω => power K ω * F ω) (σ n) := by
  obtain ⟨M,_,hh⟩ := bounded hk hi
  have hc : Continuous (power K) :=
    (((continuous_gauge hk.convex (mem_interior_iff_mem_nhds.mp hi)).comp
      continuous_subtype_val).inv₀ (fun ω => (gauge_good hk hi (dir_nz ω)).ne')).pow n
  refine hf.bdd_mul hc.aestronglyMeasurable ⟨M,fun ω => ?_⟩
  rw [Real.norm_eq_abs,abs_of_pos (show 0<power K ω from pow_pos (ray hk hi (dir_nz ω)).1 _)]
  exact hh ω

theorem approx (hk : PR.Solid K) (hi : 0∈interior K) (hf : Integrable F (σ n))
    (ha : ICX.Factored K F) (ε : ℝ) (he : 0<ε) :
    ∃ W : Dual n → ℝ, Continuous W ∧ (∫ ω, power K ω*|F ω-field K W ω| ∂σ n)<ε := by
  obtain ⟨M,hM,hm⟩ := bounded hk hi
  obtain ⟨W,hc,hw,hg⟩ := ICX.approx hf ha (div_pos he hM)
  have hl : Integrable (fun ω => |F ω-field K W ω|) (σ n) := (hf.sub hw).abs
  refine ⟨W,hc,(integral_mono (weighted hk hi hl) (hl.const_mul M)
    (fun ω => mul_le_mul_of_nonneg_right (hm ω) (abs_nonneg _))).trans_lt ?_⟩
  rw [integral_const_mul,mul_comm]
  exact (lt_div_iff₀ hM).mp hg

theorem price_l1 (hn : 0<n) (hk : PR.Solid K) (hi : 0∈interior K)
    (hc : PR.Solid C) (hz : 0∈interior C) (hu : PR.Solid U) (hw : 0∈interior U)
    (δ : ℝ) (hf : Integrable F (σ n)) : Integrable (price K C U δ F) (σ n) := by
  have hh := ((power_mass hn hu hw).1.sub (power_mass hn hc hz).1).div_const δ
  have ht := (weighted hk hi hf).const_mul (n:ℝ)
  unfold price
  simpa only [mul_assoc] using (hh.sub ht).abs

end Planar.IIR