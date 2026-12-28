import Mathlib.Analysis.Convex.Continuous
import NDHeightGeometry

/-! Extending the probability radius to the closed interval.
At the right endpoint no vanishing-top-level assumption is used. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Dimension
variable {n : ℕ} {s t : ℝ} {f : Space n → ℝ}

private def move (x ε : ℝ) : ℝ := if x = 0 then ε else (1-ε)*x

private theorem move_limit (x : ℝ) : Tendsto (move x) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous (move x) := by
    change Continuous (fun ε => move x ε)
    by_cases hx : x = 0
    · simp only [move,if_pos hx]; exact continuous_id
    · simp only [move,if_neg hx]; fun_prop
  have he : move x 0 = x := by by_cases hx : x = 0 <;> simp [move,hx]
  simpa only [he] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

private theorem move_estimate (h : Density s f) (hs : 0 < s) (hn : 0 < n)
    {x ε : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hε : ε ∈ Ioo (0:ℝ) 1) :
    move x ε ∈ Ioo (0:ℝ) 1 ∧ D s f x-ε ≤ D s f (move x ε) := by
  rcases hx.1.eq_or_lt with he|hp
  · rw [← he,h.D_zero hs,move,if_pos rfl]
    exact ⟨hε,h.D_lower hs hn hε⟩
  · rw [move,if_neg hp.ne']
    have hl := sub_pos.mpr hε.2
    have hu : 1-ε < 1 := sub_lt_self _ hε.1
    exact ⟨⟨mul_pos hl hp,(mul_le_of_le_one_right hl.le hx.2).trans_lt hu⟩,
      (sub_le_self _ hε.1.le).trans (h.D_antitone hs (mul_le_of_le_one_left hp.le hu.le))⟩

theorem Density.D_radius (h : Density s f) (hs : 0 < s) (hn : 0 < n) : Radius (D s f) := by
  refine ⟨⟨convex_Icc _ _,?_⟩,h.D_zero hs,D_nonneg _ _ _,fun t _ => h.D_upper hs t⟩
  intro x hx y hy a b ha hb he
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with h₀|ha
  · rw [← h₀,zero_add] at he
    simp [← h₀,he]
  rcases hb.eq_or_lt with h₀|hb
  · rw [← h₀,add_zero] at he
    simp [← h₀,he]
  by_cases e : x = y
  · rw [e,← add_mul,← add_mul,he,one_mul,one_mul]
  have hz : a*x+b*y ∈ Ioo (0:ℝ) 1 := by
    rcases lt_or_gt_of_ne e with hxy|hxy
    · exact ⟨by linarith only [hx.1,he,mul_pos hb (sub_pos.mpr hxy),congrArg (fun k => k*x) he],
        by linarith only [hy.2,mul_pos ha (sub_pos.mpr hxy),congrArg (fun k => k*y) he]⟩
    · exact ⟨by linarith only [hy.1,he,mul_pos ha (sub_pos.mpr hxy),congrArg (fun k => k*y) he],
        by linarith only [hx.2,mul_pos hb (sub_pos.mpr hxy),congrArg (fun k => k*x) he]⟩
  have hc := h.D_concave hs hn
  have hco : ContinuousOn (D s f) (Ioo 0 1) := by
    simpa only [isOpen_Ioo.interior_eq] using hc.continuousOn_interior
  have hr := (hco.continuousAt (isOpen_Ioo.mem_nhds hz)).tendsto.comp
    (((move_limit x).const_mul a).add ((move_limit y).const_mul b))
  have hl : Tendsto (fun ε => a*(D s f x-ε)+b*(D s f y-ε)) (𝓝[>] 0)
      (𝓝 (a*D s f x+b*D s f y)) := by
    have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((hi.const_sub (D s f x)).const_mul a).add
      ((hi.const_sub (D s f y)).const_mul b)
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with ε hε hε'
  obtain ⟨px,lx⟩ := move_estimate h hs hn hx ⟨hε,hε'⟩
  obtain ⟨py,ly⟩ := move_estimate h hs hn hy ⟨hε,hε'⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left lx ha.le)
    (mul_le_mul_of_nonneg_left ly hb.le)).trans (hc.2 px py ha.le hb.le he)

theorem Density.D_mStar (h : Density s f) (hs : 0 < s) (hn : 0 < n) {q : ℝ} (hq : 0 < q) :
    mStar (D s f) q ∈ Icc (0:ℝ) 1 := by
  obtain ⟨μ,hμ,hm,he⟩ := (h.D_radius hs hn).law
  rw [mStar_eq hm he hq]
  exact momR_mem hm hq

theorem Density.planar_profile {f : Space 2 → ℝ} (h : Density s f) (hs : 0 < s) :
    Profile (D s f) (law s f) :=
  ⟨h.D_radius hs (by decide),h.support hs,fun t _ => (D_pow (by decide) s f t).symm⟩

end Planar.Dimension