import HDLowBound

/-! Moment recurrence proof of the lower asymptotic. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.HD
open BP
variable {θ t : ℝ} {a : ℕ → ℝ}

theorem L_next (ht : θ ∈ Ioo (0:ℝ) 1) (hp : ∀ᶠ n in atTop, 0 < a n)
    (hx : Tendsto (fun n => a n / (n:ℝ)) atTop (𝓝 θ)) (k : ℕ)
    (hi : Tendsto (fun n => L n k (a n)) atTop (𝓝 t)) :
    Tendsto (fun n => L n (k+1) (a n)) atTop (𝓝 ((((k:ℝ)+1)*θ*t)/(1-θ))) := by
  have hv := ((hx.const_mul ((k:ℝ)+1)).mul hi).sub (L_small ht hp hx (k+2))
  have hd := ((tendsto_const_nhds (x:=(1:ℝ))).sub hx).add
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop ((k:ℝ)+1))
  rw [sub_zero] at hv
  rw [add_zero] at hd
  have hlim := hv.div hd (sub_pos.mpr ht.2).ne'
  apply hlim.congr'
  filter_upwards [hp,eventually_gt_atTop 0,hd.eventually_const_lt (sub_pos.mpr ht.2)]
    with n ha hn hn'
  rw [Pi.div_apply,div_eq_iff hn'.ne']
  have hpos : (n:ℝ) ≠ 0 := by positivity
  field_simp
  linarith only [L_step hn ha k]

theorem low_limit (ht : θ ∈ Ioo (0:ℝ) 1) (hp : ∀ᶠ n in atTop, 0 < a n)
    (he : ∀ᶠ n in atTop, avg n (BP.low 0 (a n)) = θ*(n:ℝ)) :
    Tendsto (fun n => var n (BP.low 0 (a n))) atTop (𝓝 ((θ/(1-θ))^2)) := by
  have hx := low_scale ht hp he
  have h0 : Tendsto (fun n => L n 0 (a n)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hp] with n ha
    exact (L_zero n ha).symm
  have h1 := L_next ht hp hx 0 h0
  have h2 := L_next ht hp hx 1 h1
  have hv := h2.sub (h1.pow 2)
  have hlim : (((1:ℕ):ℝ)+1)*θ*((((0:ℕ):ℝ)+1)*θ*1/(1-θ))/(1-θ) -
      ((((0:ℕ):ℝ)+1)*θ*1/(1-θ))^2 = (θ/(1-θ))^2 := by
    have hpos := sub_pos.mpr ht.2
    norm_num
    field_simp
    ring
  rw [hlim] at hv
  apply hv.congr'
  filter_upwards [hp,eventually_gt_atTop 0] with n ha hn
  exact (L_variance hn ha).symm

end Planar.HD
