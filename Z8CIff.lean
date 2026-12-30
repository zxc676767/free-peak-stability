import Z8CWeak
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8C
open ND Dimension JA
set_option maxHeartbeats 1200000
variable {n : ℕ} {f : Space n → ℝ} {a t C : ℝ}
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1
variable {X B : ℝ → ℝ} {u v p m b : ℝ}
variable {N : ℕ → ℕ} {g : ∀ j, Space (N j) → ℝ} 


theorem Weak.maximal (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j))
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a) (hw : Weak g a) :
    Tendsto (fun j => QC.kol (g j)) atTop (𝓝 (Z8B.score a)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    rw [edge_identity ha] at hc
    have e : ∀ᶠ x in 𝓝[>] (edge a), c < Real.exp (-a) - QC.Phi x :=
      ((continuous_const.sub QS.Phi_cont).continuousWithinAt).eventually (lt_mem_nhds hc)
    have hf' : ∀ᶠ x in 𝓝[>] (edge a), edge a < x := self_mem_nhdsWithin
    obtain ⟨x,hx,h₁⟩ := (hf'.and e).exists
    change edge a < x at hx
    have h₂ : Real.exp (-a) ≤ unitM.real {u | extremal a u ≤ x} := by
      have hz := cap_cdf ha (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
      rw [zero_sub,mul_neg_one] at hz
      rw [← hz]
      refine measureReal_mono ?_
      intro u hu
      change edge a + (1/Real.sqrt (V a))*cap a u ≤ x
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (one_div_nonneg.mpr (Real.sqrt_nonneg _)) hu)).trans hx.le
    have h₃ : c+QC.Phi x < unitM.real {u | extremal a u ≤ x} := (lt_sub_iff_add_lt.mp h₁).trans_le h₂
    filter_upwards [(hw x hx.ne').eventually_const_lt h₃] with j hj
    exact (lt_sub_iff_add_lt.mpr hj).trans_le ((le_abs_self _).trans (QC.kol_ge (hf j) x))
  intro c hc
  exact Eventually.of_forall fun j => (uniform_kol (hn j) (hf j) (hv j) ha hm).trans_lt hc

theorem strict_kol (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f)
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a) :
    QC.kol f < Z8B.score a := by
  refine lt_of_le_of_ne (uniform_kol hn hf hv ha hm) ?_
  intro he
  have hw := weak_of_maximal (N:=fun _ => n) (g:=fun _ => f) (fun _ => hn)
    (fun _ => hf) (fun _ => hv) ha hm (by simpa only [he] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => Z8B.score a) atTop (𝓝 (Z8B.score a))))
  have h := hw.small (fun _ => hf) (fun _ => hv) ha
  exact hv.ne (tendsto_nhds_unique h tendsto_const_nhds)

end Planar.Z8C