import XTSharp

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.XT
open Ref
variable {n : ℕ} {s t m B y z : ℝ} {e : ℕ → ℝ → ℝ}
variable {W g : ℝ → ℝ} {ε : ℝ} {μ : Measure ℝ}

def test (W g : ℝ → ℝ) (ε y : ℝ) := min (W y) (max (ε*W y-g y) 0)

theorem test_int (hw : Integrable W μ) (hg : Integrable g μ) (ε : ℝ) :
    Integrable (test W g ε) μ :=
  hw.inf (((hw.const_mul ε).sub hg).sup (integrable_zero _ _ _))

theorem test_nn (hw : 0≤W y) (g : ℝ → ℝ) (ε : ℝ) : 0≤test W g ε y :=
  le_min hw (le_max_right _ _)

theorem test_pos (ht : 0<t) (hW : ∀ y : ℝ, 0<y → 0<W y)
    (hw : IntegrableOn W (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hc : ContinuousAt W t) (hc' : ContinuousAt g t) (h₀ : g t=0) (hε : 0<ε) :
    0<(∫ y in Ioc 0 t, test W g ε y) ∧ 0<(∫ y in Ioi t, test W g ε y) := by
  have h : ContinuousAt (test W g ε) t :=
    hc.min (((hc.const_mul ε).sub hc').max continuousAt_const)
  have h₁ := hW t ht
  have hp : 0<test W g ε t := lt_min h₁
    (lt_max_of_lt_left (sub_pos.mpr (h₀.trans_lt (mul_pos hε h₁))))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (h.tendsto.eventually_const_lt hp)
  have hs : ∀ y ∈ Ioo (t-δ) (t+δ), 0<test W g ε y := by
    intro y hy
    apply hd
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have hi : IntegrableOn (test W g ε) (Ioi 0) := test_int hw hg ε
  constructor
  · refine (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy => test_nn (hW _ hy.1).le g ε)
      (hi.mono_set Ioc_subset_Ioi_self)).mpr ?_
    have hm := (Measure.measure_Ioo_pos volume).mpr (max_lt ht (sub_lt_self _ hδ))
    refine hm.trans_le (measure_mono ?_)
    intro y hy
    exact ⟨(hs y ⟨(max_lt_iff.mp hy.1).2,hy.2.trans (lt_add_of_pos_right _ hδ)⟩).ne',
      (max_lt_iff.mp hy.1).1,hy.2.le⟩
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => test_nn (hW _ (ht.trans hy)).le g ε)
    (hi.mono_set (Ioi_subset_Ioi ht.le))).mpr ?_
  have hm := (Measure.measure_Ioo_pos volume).mpr (lt_add_of_pos_right t hδ)
  refine hm.trans_le (measure_mono ?_)
  intro y hy
  exact ⟨(hs y ⟨(sub_lt_self _ hδ).trans hy.1,hy.2⟩).ne',hy.1⟩

theorem opt_test (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (B : ℝ) (hε : 0<ε) :
    0<(∫ y in Ioc 0 (cut n s), test (w n s) (optimum n s B) ε y) ∧
    0<(∫ y in Ioi (cut n s), test (w n s) (optimum n s B) ε y) := by
  have ht := (cut_spec hs).1
  refine test_pos ht (fun _ hy => w_pos n s hy) (w_int hs) (opt_int hn hs B)
    (w_cont _ _).continuousAt ?_ ?_ hε
  · exact continuousAt_const.mul ((w_cont n s).continuousAt.mul
      ((((T_continuous s).continuousAt.inv₀ (T_pos s ht).ne').sub continuousAt_const).abs))
  simp only [optimum,loss,median,sub_self,abs_zero,mul_zero]

end Planar.XT
