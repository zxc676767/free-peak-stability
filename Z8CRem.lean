import Z8CApproach
import OAAE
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

def extremal (a u : ℝ) := edge a + (1/Real.sqrt (V a)) * cap a u

theorem rem_int (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f) (ha : 0 < a) (t : ℝ) :
    Integrable (remainder f t a) unitM := by
  obtain ⟨i,j,_⟩ := qmom hn hf hv t
  obtain ⟨k,l,_⟩ := cap_moments ha
  have h := (j.const_mul (2*M a^2)).add (l.const_mul (2*(-t)^2))
  apply h.mono' (((i.aestronglyMeasurable.const_mul _).sub
    (k.aestronglyMeasurable.const_mul _)).pow _)
  filter_upwards with u
  simp only [Pi.pow_apply, Pi.sub_apply, Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith only [sq_nonneg (M a * Xq f t u + (-t)*cap a u)]

theorem rem_tendsto {s b : ℕ → ℝ} (ha : 0 < a) (hb : Tendsto b atTop (𝓝 a))
    (hs : Tendsto s atTop (𝓝 (edge a)))
    (hr : Tendsto (fun j => remainder (g j) (s j) (b j) u) atTop (𝓝 0)) :
    Tendsto (fun j => quantile (Z8A.law (g j)) u) atTop (𝓝 (extremal a u)) := by
  have Hm : ContinuousAt M a := by unfold M; fun_prop (disch := positivity)
  have ht : ContinuousAt (fun r => cap r u) a := by unfold cap; fun_prop (disch := positivity)
  have hd : Tendsto (fun j => M (b j) * Xq (g j) (s j) u - (-s j)*cap (b j) u)
      atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq,sub_zero,remainder,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using hr.sqrt
  have hv := ((hd.add (hs.neg.mul (ht.tendsto.comp hb))).div
     (Hm.tendsto.comp hb) (Mpos ha).ne').add hs
  have e : (0 + -edge a * cap a u)/M a+edge a = extremal a u := by
    unfold extremal edge
    have := Mpos ha
    have := Real.sqrt_pos.mpr (Vpos ha)
    field_simp
    ring
  rw [e] at hv
  apply hv.congr'
  filter_upwards [hb.eventually_const_lt ha] with j hj
  simp only [Pi.div_apply,Function.comp_apply,sub_add_cancel,mul_div_cancel_left₀ _ (Mpos hj).ne',Xq]

theorem extract (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j))
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hk : Tendsto (fun j => QC.kol (g j)) atTop (𝓝 (Z8B.score a))) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ u ∂unitM,
      Tendsto (fun j => quantile (Z8A.law (g (l j))) u) atTop (𝓝 (extremal a u)) := by
  obtain ⟨s,b,hb,hs,hr⟩ := approach hn hf hv ha hm hk
  have hi : ∀ᶠ j in atTop, Integrable (remainder (g j) (s j) (b j)) unitM :=
    (hb.eventually_const_lt ha).mono (fun j hj => rem_int (hn j) (hf j) (hv j) hj _)
  obtain ⟨l,hl,he⟩ := OA.ae_extract (fun _ _ => sq_nonneg _) hi hr
  refine ⟨l,hl,?_⟩
  filter_upwards [he] with u hu
  exact rem_tendsto (g:=fun j => g (l j)) ha (hb.comp hl.tendsto_atTop)
    (hs.comp hl.tendsto_atTop) hu

end Planar.Z8C