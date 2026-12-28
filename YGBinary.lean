import YBFinal
import YGResult
import ZYResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YG
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L E : ℝ}
  {F : Dir (m+2) → ℝ} {δ d l : ℕ → ℝ}
  {G : ℕ → Space (m+2) → ℝ} {R : ℕ → Trial m}

open OP
variable {c t β : ℝ}

/-- The even two-valued coefficient lies strictly between the two
median benchmarks. The bias and intercept are given by YB.binary. -/
theorem binary_rate (hk : PR.Solid K) (hz : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery K 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (hE : 0<E)
    (hm : (∫ ω, power K ω*F ω ∂σ (m+2))=0)
    (ht : 1<t) (ht' : ∀ᵐ ω ∂σ (m+2), F ω=t ∨ F ω= -1)
    (hK : ∀ y∈K, -y∈K) (hF : ∀ᵐ ω ∂σ (m+2), F (-ω)=F ω)
    (hc : c∈Ioo (-1:ℝ) 1) (ho : YB.Opt (m+2) s t c β) :
    let rate := fun u => ((m+2:ℕ):ℝ)*YH.price (m+2) s u/(2*Real.sqrt E)
    (YJ.joint s K F/(2*volume.real K))/Real.sqrt E = rate c ∧
      rate 0 < rate c ∧ rate c < (2*t/(t+1))*rate 0 := by
  intro rate
  have hx := ZT.recovery_motion hk hz hf hr hd hd'
  obtain ⟨he,hl,hu,_⟩ := YB.joint_binary hx hs hm ht ht' hK hF hc ho
  have hb := (ZY.binary hx.pos hk hz hf hm ht.le ht' hK hF).2.2.1
  have h₀ := hk.pos
  have h₁ := Real.sqrt_pos.mpr hE
  have h₂ : 0<t+1 := by linarith only [ht]
  have hv (u) : rate u =
      (volume.real K*(m+2:ℕ)*YH.price (m+2) s u/(2*volume.real K))/Real.sqrt E := by
    unfold rate
    field_simp
    ring
  have hw : (2*t/(t+1))*rate 0 =
      (QC.cost K F 0 0*YH.price (m+2) s 0/(2*volume.real K))/Real.sqrt E := by
    rw [show QC.cost K F 0 0=2*t*(volume.real K*(m+2:ℕ))/(t+1) from
      (eq_div_iff h₂.ne').mpr ((mul_comm ..).trans hb),hv]
    field_simp
    ring
  rw [hw,hv 0,hv c,←he]
  exact ⟨rfl,div_lt_div_of_pos_right (div_lt_div_of_pos_right hl (mul_pos two_pos h₀)) h₁,
    div_lt_div_of_pos_right (div_lt_div_of_pos_right hu (mul_pos two_pos h₀)) h₁⟩

end Planar.YG
