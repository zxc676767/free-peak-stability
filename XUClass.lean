import QEMotion

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XU
open Dimension ND NP NJ OQ OR HG BL Ref
variable {n : ℕ} {A B K : Set (Space n)} {x z : Space n}
  {a b c d r t u v s y : ℝ} {f g : Space n → ℝ}

/-- At and above a gauge's own peak, the slice has zero volume.
The equality case is needed for a fixed test height. -/
theorem peak (hn : 0<n) (hg : Law s g) (hk : PR.Solid K) (hz : 0∈K)
    (he : g=TD.gauge s (M g) K z) (hy : M g ≤ a*Real.exp (-y)) :
    volume.real (HI.slice g a y)=0 := by
  have hc := (((T_continuous s).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).pow n
  have ht := hc.mul_const (volume.real K)
  rw [T_zero,zero_pow hn.ne',zero_mul] at ht
  refine le_antisymm (ge_of_tendsto ht ?_) measureReal_nonneg
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv' : 0<v := hv
  have hi : HI.slice g a y ⊆ shell K z (T s v) := by
    intro w hw
    apply (TD.level_gauge hg.M_eq.1 hk hz hv').mp
    rw [←he]
    exact (mul_le_of_le_one_right hg.M_eq.1.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv'.le))).trans (hy.trans hw)
  rw [←shell_vol K z (T_pos s hv').le]
  exact measureReal_mono hi (shell_compact hk _ _).measure_lt_top.ne

theorem scaled_shell (K : Set (Space n)) (x : Space n) (a b : ℝ) :
    a • shell K x b = shell K (a • x) (a*b) := by
  rw [show a • shell K x b=(fun w => a • w) '' shell K x b from rfl,
    shell,shell,image_image]
  simp only [smul_add,smul_smul]

theorem origin_shell (K : Set (Space n)) (t : ℝ) : shell K 0 t = t • K := by
  simp only [shell,zero_add]
  rfl

/-- Every rescaled comparison slice has zero volume or is a translated
positive dilation of the same body, including arbitrary peak shifts. -/
theorem classify (hn : 0<n) (ha : 0<a) (hg : Law s g) (hk : PR.Solid K) (hz : 0∈K)
    (he : g=TD.gauge s (M g) K z) (ht : 0<t) (y : ℝ) :
    let D := t • HI.slice g a y
    IsCompact D ∧ (volume.real D=0 ∨ ∃ u>0, D=shell K (t • z) u) := by
  refine ⟨(hg.compact_ge (mul_pos ha (Real.exp_pos (-y)))).smul t,?_⟩
  rcases le_or_gt (M g) (a*Real.exp (-y)) with h|h
  · left
    rw [NI.smul_volume _ ht.le,peak hn hg hk hz he h,mul_zero]
  right
  let p := a*Real.exp (-y)
  let v := Real.log (M g/p)
  have hp : 0<p := mul_pos ha (Real.exp_pos _)
  have hv : 0<v := Real.log_pos ((one_lt_div hp).mpr h)
  have hmg := hg.M_eq.1
  have h₁ : p = M g*Real.exp (-v) := by
    rw [Real.exp_neg,show Real.exp v=M g/p from Real.exp_log (div_pos hmg hp),
      inv_div,mul_div_cancel₀ _ hmg.ne']
  have h₂ : HI.slice g a y=shell K z (T s v) := by
    ext w
    change p≤g w ↔ _
    rw [h₁]
    exact (congrArg (fun F => M g*Real.exp (-v) ≤ F w) he).to_iff.trans
      (TD.level_gauge hmg hk hz hv)
  refine ⟨_,mul_pos ht (T_pos s hv),?_⟩
  rw [h₂,scaled_shell]

end Planar.XU
