import NPSequence

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension NJ
variable {n : ℕ} {K : Set (Space n)} {z x : Space n}
theorem distance_nonpos {M t r : ℝ} {p : Space n →L[ℝ] ℝ} {ω : Dir n}
    (hm : 0<M) (hr : 0<r) (hb : r≤M) (hp : ‖p‖≤M)
    (he : r*p ω.1=1) (hx : p x≤0) (ht : 0<t) :
    ‖x‖≤(M^2+1)*dist (t • ω.1) x := by
  have hd : ‖ω.val‖=1 := by simp
  have h₁ : t ≤ M^2*‖t • ω.1-x‖ := by
    have h₂ : t ≤ r*p (t • ω.1-x) := by
      rw [map_sub,map_smul,smul_eq_mul,mul_sub,←mul_assoc,mul_comm r t,mul_assoc,he,mul_one]
      exact (le_sub_self_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos hr.le hx)
    have h₃ := p.le_opNorm (t • ω.1-x)
    rw [Real.norm_eq_abs] at h₃
    refine h₂.trans ?_
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₃) hr.le).trans
      (mul_le_mul hb (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (by positivity) hm.le)
  have h₄ := norm_sub_le (t • ω.1) (t • ω.1-x)
  rw [sub_sub_cancel,norm_smul,hd,mul_one,Real.norm_of_nonneg ht.le] at h₄
  rw [dist_eq_norm]
  linarith only [h₁,h₄]

/-- A spatial vector nonpositive on almost every normalized radial
supporting functional must vanish. -/
theorem separating_le (hn : 0<n) (hK : PR.Solid K) (hz : z∈interior K)
    (hx : ∀ᵐ ω ∂σ n, NP.nu K z ω x≤0) : x=0 := by
  by_contra h
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  haveI : Nontrivial (Space n) := by unfold Space; infer_instance
  let J := prof hK hz
  obtain ⟨M,hM,hb⟩ := LD.profile_bound J
  have hc : LD.closeTo J (fun _ => J) := by
    simp only [LD.closeTo,hausdorffDist_self_zero]
    exact tendsto_const_nhds
  obtain ⟨_,hB⟩ := (hb _ hc).exists
  let a := ‖x‖/(M^2+1)
  have h₀ : 0<a := div_pos (norm_pos_iff.mpr h) (by positivity)
  let S := ball x a
  let g := S.indicator (fun _ => (1:ℝ))
  have hm : MeasurableSet S := measurableSet_ball
  have hs : volume S<⊤ := measure_ball_lt_top
  have hi : Integrable g := (integrable_indicator_iff hm).mpr
    (integrableOn_const.mpr (Or.inr hs))
  have hp : 0<∫ y, g y := by
    rw [show g=S.indicator (fun _ => (1:ℝ)) from rfl,
      integral_indicator_const _ hm,smul_eq_mul,mul_one]
    exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume (ball_mem_nhds x h₀)).ne' hs.ne
  have he : rad 0 g =ᵐ[σ n] (fun _ => (0:ℝ)) := by
    filter_upwards [hx,hB,LD.normal_ae J] with ω hw hw' hh
    rw [NP.nu,dif_pos (And.intro hK hz)] at hw
    change LD.normal J ω x≤0 at hw
    have hr : 0<J.r ω := radius_pos hK hz ω
    change rad 0 g ω=0
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have hle := distance_nonpos hM hr hw'.1 (hw'.2 _ hh.1) hh.1.2 hw ht
    have hn : t • ω.val ∉ S := by
      intro h'
      exact not_lt.mpr hle ((lt_div_iff₀' (by positivity : 0<M^2+1)).mp (mem_ball.mp h'))
    rw [along,zero_add,show g (t • ω.val)=0 from indicator_of_not_mem hn _,smul_zero]
  rw [←(polar 0 hi).2.1,integral_congr_ae he,integral_zero] at hp
  exact lt_irrefl _ hp


theorem constant_normal (hn : 0<n) (hK : PR.Solid K) (hz : z∈interior K) {a : ℝ}
    (hx : ∀ᵐ ω ∂σ n, NP.nu K z ω x=a) : a=0 ∧ x=0 := by
  have h : x=0 := by
    rcases le_total a 0 with h|h
    · exact separating_le hn hK hz (hx.mono fun _ he => he.trans_le h)
    have hh : -x=0 := by
      apply separating_le hn hK hz
      filter_upwards [hx] with ω hω
      rw [map_neg,hω]
      exact neg_nonpos.mpr h
    exact neg_eq_zero.mp hh
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  haveI : Nontrivial (Space n) := by unfold Space; infer_instance
  refine ⟨?_,h⟩
  by_contra ha
  obtain ⟨y,hy⟩ := exists_ne (0:Space n)
  apply hy
  apply separating_le hn hK hz
  filter_upwards [hx] with ω hω
  rw [h,map_zero] at hω
  exact (ha hω.symm).elim

end Planar.PC

