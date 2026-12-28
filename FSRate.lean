import FSRateParam

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {s : ℝ}

theorem rate_algebra {k e d q h r L : ℝ} (he : 0 < e) (hk : 0 < k) (hh : h < 1)
    (hq : q+k*d^2=k*e) (hr : L = r*(h/(k*(1-h)))^2) :
    k/2+((h/k)^2-d^2)/e*(k/2)+((h/k)^2/e)*(r/(1-h)^2-k/2) = (q/2+L)/e := by
  rw [hr]
  rw [show q = k*e-k*d^2 from eq_sub_of_add_eq hq]
  have hh' := sub_pos.mpr hh
  field_simp
  ring

theorem rate_limit {s C : ℝ} (hs : 0 < 1+s) (hc : 0 ≤ C) (e q d h : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝[>] 0))
    (h₁ : ∀ i, 0 ≤ q i ∧ q i+(1+s)*(d i)^2=(1+s)*e i ∧
      0 ≤ h i ∧ |h i-(1+s)*d i| ≤ C*q i) :
    let c := fun i => h i/((1+s)*(1-h i))
    (∀ᶠ i in atTop, h i < 1 ∧ 0 ≤ c i) ∧ Tendsto c atTop (𝓝 0) ∧
      Tendsto (fun i => (q i/2+V.Free.lost 1 s (c i))/e i) atTop (𝓝 ((1+s)/2)) := by
  intro c
  obtain ⟨h₀,hx,hx'⟩ := rate_param hs hc he h₁
  have hp : ∀ᶠ i in atTop, h i < 1 ∧ 0 ≤ c i := by
    filter_upwards [h₀.eventually (eventually_lt_nhds one_pos)] with i hi
    exact ⟨hi,div_nonneg (h₁ i).2.2.1 (mul_pos hs (sub_pos.mpr hi)).le⟩
  have ht : Tendsto c atTop (𝓝 0) := by
    have hh := h₀.div ((h₀.const_sub 1).const_mul (1+s)) (by positivity)
    rw [zero_div] at hh
    exact hh
  refine ⟨hp,ht,?_⟩
  have hr := rate_zero hs ht (hp.mono fun _ hi => hi.2)
  have hv := (hr.div ((h₀.const_sub 1).pow 2) (by norm_num)).sub_const ((1+s)/2)
  rw [sub_zero,one_pow,div_one,sub_self] at hv
  have hu := times_small hx' hv
  have hw := ((hx.mul_const ((1+s)/2)).const_add ((1+s)/2)).add hu
  rw [zero_mul,add_zero,add_zero] at hw
  refine hw.congr' ?_
  filter_upwards [he.eventually self_mem_nhdsWithin,hp] with i hi hi'
  exact rate_algebra hi hs hi'.1 (h₁ i).2.1 (rate_eq s (c i))

end Planar.FS
