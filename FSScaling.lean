import FSRef

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {s : ℝ}

/-- Uniform control of the model parameter and of the cost of moving
the comparison peak, with no sign hypothesis on the mean difference. -/
theorem scaling {k b B C δ : ℝ} (hk : 0 < k) (hc : 0 ≤ C) (hd : 0 < δ)
    (hb : k/2 < b) (hB : b < B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ d q h : ℝ, 0 ≤ q → q+k*d^2 ≤ k*ε → 0 ≤ h → h ≤ k*d+C*q →
      h < 1 ∧ 0 ≤ h/(k*(1-h)) ∧ h/(k*(1-h)) < δ ∧ q/2+b*(h/(k*(1-h)))^2 ≤ B*ε := by
  let A := k*(1+C)
  let D := 2*(C+A)
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  have hb' : 0 < b := by linarith only [hk,hb]
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have hsmall {u v : ℝ} (hv : 0 < v) : ∀ᶠ ε : ℝ in 𝓝[>] 0, u * Real.sqrt ε < v := by
    have he := hr.const_mul u
    rw [mul_zero] at he
    exact he.eventually (eventually_lt_nhds hv)
  filter_upwards [self_mem_nhdsWithin,hr.eventually (eventually_lt_nhds one_pos),
    hsmall (u:=A) (show (0:ℝ)<1/2 by norm_num),hsmall (u:=1+D) hd,
    hsmall (u:=b*(2*D+D^2)) (sub_pos.mpr hB)] with ε hε hr₁ ha ha' hC
  intro d q h hq hq' hh hh'
  have he : 0 ≤ ε := le_of_lt hε
  have hq₀ : q ≤ k*ε := by linarith only [hq',mul_nonneg hk.le (sq_nonneg d)]
  have hp : d^2 ≤ ε := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [hq',hq]
  have hr₀ := Real.sqrt_nonneg ε
  have hrs := Real.sq_sqrt he
  have hdr : |d| ≤ Real.sqrt ε := by nlinarith only [hr₀,hp,hrs,sq_abs d]
  have her : ε ≤ Real.sqrt ε := by nlinarith only [hr₀,hr₁,hrs]
  have hhh : h ≤ k*(|d|+C*ε) := by
    linarith only [hh',mul_le_mul_of_nonneg_left (le_abs_self d) hk.le,
      mul_le_mul_of_nonneg_left hq₀ hc]
  have hhr : h ≤ A*Real.sqrt ε := by
    unfold A
    linarith only [hhh,mul_le_mul_of_nonneg_left hdr hk.le,
      mul_le_mul_of_nonneg_left her (mul_nonneg hk.le hc)]
  have hhalf := hhr.trans_lt ha
  have h1 : h < 1 := by linarith only [hhalf]
  have hpos := mul_pos hk (sub_pos.mpr h1)
  have hn := div_nonneg hh hpos.le
  have hc' : h/(k*(1-h)) ≤ |d|+D*ε := by
    rw [div_le_iff₀ hpos]
    apply hhh.trans
    rw [mul_comm (|d|+D*ε),mul_assoc k]
    apply mul_le_mul_of_nonneg_left _ hk.le
    have hh₁ : h*|d| ≤ A*ε := by
      have hh₂ := mul_le_mul hhr hdr (abs_nonneg d) (mul_nonneg hA.le hr₀)
      rwa [mul_assoc,← sq,hrs] at hh₂
    have hh₂ := mul_le_mul_of_nonneg_right hhalf.le (mul_nonneg hD.le he)
    have heq : D*ε = 2*(C+A)*ε := rfl
    linarith only [hh₁,hh₂,heq]
  refine ⟨h1,hn,hc'.trans_lt (lt_of_le_of_lt ?_ ha'),?_⟩
  · linarith only [hdr,mul_le_mul_of_nonneg_left her hD.le]
  have hs : (h/(k*(1-h)))^2 ≤ d^2+(2*D+D^2)*Real.sqrt ε*ε := by
    apply (pow_le_pow_left₀ hn hc' 2).trans
    linarith only [sq_abs d,mul_le_mul_of_nonneg_left hdr (mul_nonneg hD.le he),
      mul_le_mul_of_nonneg_left her (mul_nonneg (sq_nonneg D) he)]
  have hs' : q/2+b*d^2 ≤ b*ε := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [mul_le_mul_of_nonneg_left hq' hb'.le,mul_le_mul_of_nonneg_right hb.le hq]
  linarith only [hs',mul_le_mul_of_nonneg_left hs hb'.le,mul_le_mul_of_nonneg_right hC.le he]

end Planar.FS
