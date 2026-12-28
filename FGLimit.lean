import FGSeries

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
open BP Ref Center
variable {n m : ℕ} {s x z t : ℝ}

variable {R : ℝ → ℕ → ℝ}

theorem series_limit (hs : 0 < 1+((m+2:ℕ):ℝ)*s) (x z : ℝ)
    (hr : ∀ i, ContinuousAt (fun t => R t i) 0) :
    Tendsto (fun t => vgap (m+2) s (series m s x z R t)/t^2)
      (𝓝[>] 0) (𝓝 (x^2-z)) := by
  let M (t : ℝ) := series m s x z R t 0
  let d (t : ℝ) := x*J (m+2) s 0 + t*((↑(m+2:ℕ):ℝ)*(↑(m+1:ℕ):ℝ)/2*z*D (m+2) s (J m s)) +
        t^2*D (m+2) s (R t)
  let p (t : ℝ) := z*J (m+2) s 0 + t*Q (m+2) s (R t)
  have hm : ContinuousAt M 0 := by unfold M series; fun_prop
  have hd : ContinuousAt d 0 := by unfold d D; fun_prop
  have hp : ContinuousAt p 0 := by unfold p Q; fun_prop
  have h₀ : M 0 = J (m+2) s 0 := by simp [M,series]
  have hz : 0 < M 0 := h₀.symm ▸ J_pos hs
  have hct := ((hd.div hm hz.ne').pow 2).sub (hp.div hm hz.ne')
  have ht : Tendsto (fun t => (d t/M t)^2-p t/M t) (𝓝[>] 0) (𝓝 ((d 0/M 0)^2-p 0/M 0)) :=
    hct.tendsto.mono_left nhdsWithin_le_nhds
  rw [h₀,show d 0 = x*J (m+2) s 0 by simp [d],
    show p 0 = z*J (m+2) s 0 by simp [p],mul_div_cancel_right₀ _ (J_pos hs).ne',
    mul_div_cancel_right₀ _ (J_pos hs).ne'] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hm.tendsto.eventually (eventually_gt_nhds hz))] with t ht hM
  have ht' : 0 < t := ht
  have hM' : 0 < M t := hM
  rw [identity _ _ _ hM'.ne',(series_rules hs x z R t).1,(series_rules hs x z R t).2]
  change (d t/M t)^2 - p t/M t = ((t*d t/M t)^2 - t^2*p t/M t)/t^2
  field_simp
  ring

end Planar.FG
