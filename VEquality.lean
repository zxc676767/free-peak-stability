import VModel
import TPPaper
import BPPath
import BLExtremal

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε : ℝ} {f : Space n → ℝ}


theorem exact_gauge (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    BL.variance f ≤ sigma2 n s ∧
    (BL.variance f = sigma2 n s ↔
      ∃ z K, PR.Solid K ∧ 0 ∈ K ∧ M f * volume.real K * moment n (T s) 0 = 1 ∧
        f = TD.gauge s (M f) K z) := by
  refine ⟨(h.var_sharp hn hs).1,(h.var_sharp hn hs).2.trans ?_⟩
  rw [← TD.gauges hn hs h.M_eq.1]
  exact ⟨fun e => ⟨h,rfl,e⟩,fun e => e.2.2⟩

theorem zero_dist (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    TD.dist s f = 0 ↔ errorV s f = 0 := by
  rw [TD.zero_iff h hn hs,errorV,sub_eq_zero]
  exact (h.var_sharp hn hs).2.symm.trans eq_comm

theorem peak_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) : 0 < peak n s := by
  have ht := TS.center_pos hn hs
  rw [peak,ref_eq hs ht]
  exact p₀_pos hs ht

theorem gap_zero (hs : 0 < 1+(n:ℝ)*s) : gap n s 0 = 0 := by
  rw [gap,high_zero,ref_var hs,sub_self]

theorem gap_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hc : 0 < c) : 0 < gap n s c := by
  obtain ⟨f,hf,_,_,hm,hv⟩ := BL.realize hn hs one_pos (high_arc s hc.le)
  have e := hf.var_sharp hn hs
  rw [gap,← hv]
  exact sub_pos.mpr (lt_of_le_of_ne e.1 (fun h => (high_range hn hs hc).2.ne
    (hm.symm.trans (e.2.mp h))))

theorem gap_continuous (hs : 0 < 1+(n:ℝ)*s) :
    ContinuousOn (gap n s) (Ici 0) := by
  let u := fun c : ℝ => c/(1+c)
  have lt : ∀ c ∈ Ici (0:ℝ), u c < 1 := by
    intro c hc
    have h : 0 ≤ c := hc
    exact (div_lt_iff₀ (by positivity : 0 < 1+c)).mpr (by linarith)
  have hu : ContinuousOn u (Ici 0) :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id)
      (fun _ hc => (add_pos_of_pos_of_nonneg one_pos hc).ne')
  have map : MapsTo (fun c => ((1:ℝ),u c)) (Ici 0) (BP.J ×ˢ BP.J) :=
    fun c hc => ⟨⟨zero_le_one,le_rfl⟩,div_nonneg hc (add_nonneg zero_le_one hc),(lt c hc).le⟩
  apply (continuousOn_const (c:=sigma2 n s) |>.sub
    ((blend_var hs).comp (continuousOn_const.prodMk hu) map)).congr
  intro c hc
  have hv : 0 ≤ c := hc
  have he : inflate (u c) = c := by
    unfold inflate u
    have h : 0 < 1+c := by positivity
    rw [div_eq_iff (sub_pos.mpr (lt c hc)).ne']
    dsimp only [u]
    field_simp
  simp only [Function.comp_apply,gap,shift_var_eq n s (lt c hc),he]

end Planar.V
