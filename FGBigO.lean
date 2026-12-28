import FGMixture

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
open BP Ref Center
variable {n m : ℕ} {s x z t : ℝ}

theorem times_power {F G : ℝ → ℝ} {b : ℝ} (k : ℕ)
    (hd : DifferentiableAt ℝ G 0) (hz : G 0 = b)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), F t = t^k * G t) :
    (fun t => F t - b*t^k) =O[𝓝[>] (0:ℝ)] (fun t => t^(k+1)) := by
  have hb : (fun t => G t-b) =O[𝓝[>] (0:ℝ)] (fun t => t) := by
    simpa only [hz,sub_zero] using hd.isBigO_sub.mono (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨C,hC⟩ := isBigO_iff.mp hb
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [he,hC] with t ht ht'
  rw [ht,show t^k*G t-b*t^k=(G t-b)*t^k by ring,norm_mul,pow_succ',norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht' (norm_nonneg _)

theorem rest_diff (m : ℕ) (s : ℝ) (a : ℕ → ℝ) (i : ℕ) :
    DifferentiableAt ℝ (fun t => rest m s a t i) 0 := by
  unfold rest
  fun_prop

variable {R : ℝ → ℕ → ℝ}

theorem series_bound (hs : 0 < 1+((m+2:ℕ):ℝ)*s) (x z : ℝ)
    (hr : ∀ i, DifferentiableAt ℝ (fun t => R t i) 0) :
    (fun t => vgap (m+2) s (series m s x z R t)-(x^2-z)*t^2)
      =O[𝓝[>] (0:ℝ)] (fun t => t^3) := by
  let M (t : ℝ) := series m s x z R t 0
  let d (t : ℝ) := x*J (m+2) s 0 + t*((↑(m+2:ℕ):ℝ)*(↑(m+1:ℕ):ℝ)/2*z*D (m+2) s (J m s)) +
        t^2*D (m+2) s (R t)
  let p (t : ℝ) := z*J (m+2) s 0 + t*Q (m+2) s (R t)
  have hm : DifferentiableAt ℝ M 0 := by unfold M series; fun_prop
  have hd : DifferentiableAt ℝ d 0 := by unfold d D; fun_prop
  have hp : DifferentiableAt ℝ p 0 := by unfold p Q; fun_prop
  have h₀ : M 0 = J (m+2) s 0 := by simp [M,series]
  have hz : 0 < M 0 := h₀.symm ▸ J_pos hs
  have hct := ((hd.div hm hz.ne').pow 2).sub (hp.div hm hz.ne')
  refine times_power 2 (G:=fun t => (d t/M t)^2-p t/M t) hct ?_ ?_
  · dsimp only
    rw [h₀,show d 0 = x*J (m+2) s 0 by simp [d],
      show p 0 = z*J (m+2) s 0 by simp [p],mul_div_cancel_right₀ _ (J_pos hs).ne',
      mul_div_cancel_right₀ _ (J_pos hs).ne']
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (hm.continuousAt.tendsto.eventually (eventually_gt_nhds hz))] with t hM
  have hM' : 0 < M t := hM
  rw [identity _ _ _ hM'.ne',(series_rules hs x z R t).1,(series_rules hs x z R t).2]
  change (t*d t/M t)^2 - t^2*p t/M t = t^2*((d t/M t)^2 - p t/M t)
  ring

end Planar.FG
