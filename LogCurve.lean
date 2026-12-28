import Tangents
import LogAverage

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.Compare
variable {D E : ℝ → ℝ} {q b t : ℝ}

theorem log_curve (hd : Radius D) (he : Radius E) (hq : 0 < q) (hu : q ≤ 1) :
    Curve q b (fun t => mix D E t * (-Real.log t)) := by
  have hn := nice_mix hd he
  refine ⟨⟨fun t ht => (mix_cont hd he ht).mul
    (Real.continuousAt_log ht.1.ne').neg,log_int hn hq⟩,?_⟩
  intro t ht
  obtain ⟨hx,y,hy,hy0,hys⟩ := mix_jet hd he ht
  have hj := sub_nonneg.mpr (avg_log_lower hn (mix_decr hd he) hq ht)
  have hl := (Delta.log_kernels hq hu ht.1 ht.2 hx hy0 hys hj (le_refl 0)).1
  let d := y*(-Real.log t)+mix D E t * (-t⁻¹)
  have ha : 0 < accel q (fun s => mix D E s * (-Real.log s)) t d := by
    apply pos_of_mul_pos_right _ hq.le
    convert hl using 1
    unfold accel d
    dsimp only
    have := ht.1
    field_simp
    ring
  exact ⟨d,hy.mul (Real.hasDerivAt_log ht.1.ne').neg.hasDerivWithinAt,ha.le,fun _ => ha⟩

theorem log2_curve (hd : Radius D) (he : Radius E) (hq : 0 < q) (hu : q ≤ 1) :
    Curve q b (fun t => mix D E t * hlog q t) := by
  have hn := nice_mix hd he
  have hj (s : ℝ) (hs : s ∈ J) :
      HasDerivAt (hlog q) (2*Real.log s*s⁻¹+2*s⁻¹/q) s := by
    have h := Real.hasDerivAt_log hs.1.ne'
    convert (h.pow 2).add ((h.const_mul (2:ℝ)).div_const q) using 1
    norm_num
  refine ⟨⟨fun t ht => (mix_cont hd he ht).mul (hj t ht).continuousAt,log2_int hn hq⟩,?_⟩
  intro t ht
  obtain ⟨hx,y,hy,hy0,hys⟩ := mix_jet hd he ht
  have hI := sub_nonneg.mpr (avg_log2_lower hn (mix_decr hd he) hq ht)
  have hl := (Delta.log_kernels hq hu ht.1 ht.2 hx hy0 hys (le_refl 0) hI).2
  let d := y*hlog q t + mix D E t * (2*Real.log t*t⁻¹+2*t⁻¹/q)
  have ha : 0 < accel q (fun s => mix D E s * hlog q s) t d := by
    apply pos_of_mul_pos_right _ hq.le
    convert hl using 1
    unfold accel d hlog
    dsimp only
    have := ht.1
    field_simp
    ring
  exact ⟨d,hy.mul (hj t ht).hasDerivWithinAt,ha.le,fun _ => ha⟩

end Planar.Compare
