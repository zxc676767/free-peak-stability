import Z8CLow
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

theorem point_near (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f) {x : ℝ}
    (hx : 1/2 < x) (hk : x < QC.kol f) :
    ∃ t, x < point f t := by
  by_contra! he
  apply hk.not_le
  apply QC.kol_le hf
  intro t
  refine abs_le.mpr ⟨?_,he t⟩
  have h := Z8B.reverse hn hf hv (Z8A.mean_lower hn hf hv) t
  linarith

theorem PointNear (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j))
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hk : Tendsto (fun j => QC.kol (g j)) atTop (𝓝 (Z8B.score a))) :
    ∃ s : ℕ → ℝ, Tendsto (fun j => point (g j) (s j)) atTop (𝓝 (Z8B.score a)) := by
  let x := fun j : ℕ => QC.kol (g j) - 1/Real.sqrt j
  have hx : Tendsto x atTop (𝓝 (Z8B.score a)) := by
    have h := hk.sub ((QS.sqrt_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop 1)
    rwa [sub_zero] at h
  have hex : ∀ j, ∃ t, (0 < j ∧ 1/2 < x j) → x j < point (g j) t := by
    intro j
    by_cases h : 0 < j ∧ 1/2 < x j
    · have h' : 0 < (j:ℝ) := by exact_mod_cast h.1
      obtain ⟨t,ht⟩ := point_near (hn j) (hf j) (hv j) h.2
        (sub_lt_self _ (by positivity : 0 < 1/Real.sqrt (j:ℝ)))
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose s hs using hex
  refine ⟨s,tendsto_of_tendsto_of_tendsto_of_le_of_le' hx tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop 0,hx.eventually_const_lt
      (show 1/2 < Z8B.score a by linarith only [(Z8B.at_max ha hm).2.2])] with j hj hh
    exact (hs j ⟨hj,hh⟩).le
  exact Eventually.of_forall fun j => point_bound (hn j) (hf j) (hv j) ha hm _

def remainder (f : Space n → ℝ) (s b u : ℝ) :=
  (M b * Xq f s u - (-s) * cap b u)^2

theorem approach (hn : ∀ j, 0 < N j) (hf : ∀ j, Law 0 (g j))
    (hv : ∀ j, 0 < BL.variance (g j))
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a)
    (hk : Tendsto (fun j => QC.kol (g j)) atTop (𝓝 (Z8B.score a))) :
    ∃ s b : ℕ → ℝ, Tendsto b atTop (𝓝 a) ∧ Tendsto s atTop (𝓝 (edge a)) ∧
      Tendsto (fun j => ∫ u,remainder (g j) (s j) (b j) u ∂unitM) atTop (𝓝 0) := by
  obtain ⟨s,hs⟩ := PointNear hn hf hv ha hm hk
  let b := fun j => -Real.log (QC.cdf (g j) (s j))
  have h : ∀ᶠ j in atTop, 0 < b j ∧ Real.exp (-b j) = QC.cdf (g j) (s j) ∧
      point (g j) (s j) ≤ Z8B.score (b j) ∧
      (∫ u,remainder (g j) (s j) (b j) u ∂unitM) ≤ M (b j)^2-(-s j)^2*V (b j) := by
    filter_upwards [hs.eventually_const_lt (show 1/2 < Z8B.score a by
      linarith only [(Z8B.at_max ha hm).2.2])] with j hj
    obtain ⟨r,hr,_,he,_,hs',hg⟩ := point_control (hn j) (hf j) (hv j) hj
    have e : b j = r := by unfold b; rw [← he,Real.log_exp,neg_neg]
    rw [e]
    exact ⟨hr,he,hs',hg⟩
  have hp := h.mono (fun j hj => hj.1)
  have hb : Tendsto b atTop (𝓝 a) := by
    apply (Z8B.maximizing_iff ha hm hp).mp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hs tendsto_const_nhds
      (h.mono (fun _ hj => hj.2.2.1)) (hp.mono (fun _ hj => hm hj))
  have ht : Tendsto (fun j => QC.Phi (s j)) atTop (𝓝 (QC.Phi (edge a))) := by
    have ht := hb.neg.rexp.sub hs
    rw [edge_identity ha,sub_sub_cancel] at ht
    apply ht.congr'
    filter_upwards [h] with j hj
    simp only [point,hj.2.1,sub_sub_cancel]
  have hz : Tendsto s atTop (𝓝 (edge a)) := by
    apply tendsto_order.mpr
    exact ⟨fun _ h => (ht.eventually_const_lt (QS.Phi_inc h)).mono
      (fun _ hh => QS.Phi_inc.lt_iff_lt.mp hh),
      fun _ h => (ht.eventually_lt_const (QS.Phi_inc h)).mono
      (fun _ hh => QS.Phi_inc.lt_iff_lt.mp hh)⟩
  refine ⟨s,b,hb,hz,?_⟩
  have Hm : ContinuousAt M a := by unfold M; fun_prop (disch := positivity)
  have Hv : ContinuousAt V a := by unfold V; fun_prop (disch := positivity)
  have hh := ((Hm.tendsto.comp hb).pow 2).sub ((hz.neg.pow 2).mul (Hv.tendsto.comp hb))
  have he : M a^2 - (-edge a)^2*V a = 0 := by
    rw [edge,neg_neg,div_pow,Real.sq_sqrt (Vpos ha).le,div_mul_cancel₀ _ (Vpos ha).ne',
      sub_self]
  rw [he] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun j => integral_nonneg (fun u => sq_nonneg _))
    (h.mono (fun _ hj => hj.2.2.2))

end Planar.Z8C