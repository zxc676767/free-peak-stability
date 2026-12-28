import PRRealize
import BPChange

/-! Native transformed-time hypotheses of the profile correspondence.
The boundary ratio used by Arc is a consequence of concavity and
positivity on the open interval, requiring no extension at zero. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.PR
open Dimension Ref CX BP
variable {n : ℕ} {s m x y : ℝ} {R : ℝ → ℝ}

theorem time_mem (s : ℝ) (hx : 0 < x) : T s x ∈ BP.interval s :=
  ⟨T_pos s hx,cap_above s x⟩

theorem boundary_ratio (hp : ∀ t ∈ BP.interval s, 0 < R t)
    (hc : ConcaveOn ℝ (BP.interval s) R) (hx : 0 < x) (hxy : x < y) :
    T s x * R (T s y) ≤ T s y * R (T s x) := by
  let g : ℝ → ℝ := fun u => (T s x - T s u)*R (T s y)
  let k : ℝ → ℝ := fun u => (T s y - T s u)*R (T s x)
  have hg : Continuous g := (continuous_const.sub (T_continuous s)).mul continuous_const
  have hk : Continuous k := (continuous_const.sub (T_continuous s)).mul continuous_const
  suffices g 0 ≤ k 0 by simpa only [g,k,T_zero,sub_zero] using this
  apply le_of_tendsto_of_tendsto
    ((hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
    ((hk.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (isOpen_Iio.mem_nhds (show (0:ℝ) ∈ Iio x from hx))] with u hu hux
  have h₁ := sub_pos.mpr (T_strict s (show u < x from hux))
  have h₂ := sub_pos.mpr (T_strict s hxy)
  have h₃ := sub_pos.mpr (T_strict s ((show u < x from hux).trans hxy))
  have he := hc.2 (time_mem s hu) (time_mem s (hx.trans hxy))
    (div_pos h₂ h₃).le (div_pos h₁ h₃).le (by rw [← add_div,div_eq_iff h₃.ne']; ring)
  simp only [smul_eq_mul] at he
  rw [show (T s y - T s x) / (T s y - T s u) * T s u +
      (T s x - T s u) / (T s y - T s u) * T s y = T s x by field_simp; ring] at he
  have hh := le_trans (le_add_of_nonneg_left (mul_nonneg (div_pos h₂ h₃).le
    (hp _ (time_mem s hu)).le)) he
  rw [div_mul_eq_mul_div,div_le_iff₀' h₃] at hh
  exact hh

theorem arc_of_concavity (hp : ∀ t ∈ BP.interval s, 0 < R t)
    (hm : MonotoneOn R (BP.interval s)) (hc : ConcaveOn ℝ (BP.interval s) R) :
    Arc s (fun y => R (T s y)) := by
  refine ⟨fun _ hx => hp _ (time_mem s hx),fun _ hx _ hy hxy =>
    hm (time_mem s hx) (time_mem s hy) ((T_strict s).monotone hxy),
    fun _ _ hx hxy => boundary_ratio hp hc hx hxy,?_⟩
  intro x y z a b hx hy _ ha hb hw he
  simpa only [smul_eq_mul,he] using hc.2 (time_mem s hx) (time_mem s hy) ha hb hw

theorem profile_converse (hn : 0 < n) (hM : 0 < m)
    (hp : ∀ t ∈ BP.interval s, 0 < R t) (hm : MonotoneOn R (BP.interval s))
    (hc : ConcaveOn ℝ (BP.interval s) R)
    (h0 : (∫ y in Ioi (0:ℝ), Real.exp (-y) * (R (T s y))^n) = 1) :
    ∃ (f : Space n → ℝ) (c : ℝ), 0 < c ∧ ND.Law s f ∧ M f = m ∧ f 0 = m ∧
      ∀ t ∈ BP.interval s, ND.level f (BP.time s t) = Metric.closedBall 0 (c*R t) ∧
        M f * volume.real (ND.level f (BP.time s t)) = (R t)^n := by
  obtain ⟨f,c,hc',hf,hf',hz,he⟩ := realize_balls hn hM (arc_of_concavity hp hm hc)
    (by simpa only [moment,pow_zero,mul_one] using h0)
  refine ⟨f,c,hc',hf,hf',hz,?_⟩
  intro t ht
  obtain ⟨y,hy,rfl⟩ := reach ht.1 ht.2
  rw [time_T]
  exact he y hy

end Planar.PR
