import BAHComparison
import BAQDef
import PRPeakLevel

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAH
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v y B C t : ℝ} {f g : Space n → ℝ}
  {F G : ℕ → Space n → ℝ} {τ : ℕ → ℝ} {L : ℝ → ℝ} {j : ℕ}

open JGTV
variable {e : Space n ≃L[ℝ] Space n} {o w z x : Space n} {D : Set (Space n)} {a : ℝ}

theorem fit_of_matches (hg : BAQ.Matches s u v f g e o w z D a x) :
    Fit s f g (BAQ.shift s u v f D) :=
  ⟨hg.1,hg.2.1,hg.2.2.1⟩

theorem delta_chart (he : MeasurePreserving e volume volume)
    (A B : Set (Space n)) (o z : Space n) :
    HG.delta (NJ.center (LT.aff e o '' A) z) (NJ.center (LT.aff e o '' B) z) = HG.delta A B := by
  have h (X Y : Set (Space n)) :
      NJ.center X z \ NJ.center Y z = NJ.center (X \ Y) z := rfl
  rw [HG.delta,h,h,OP.center_vol,OP.center_vol,← image_diff (LT.aff_inj e o),
    ← image_diff (LT.aff_inj e o),LT.volume_aff he,LT.volume_aff he,HG.delta]

theorem gap_chart (hn : 0<n) (hf : Law s f)
    (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f)
    (he : MeasurePreserving e volume volume) (hy : 0<y) (hg : Law s g)
    (o w z : Space n) :
    HI.gap (M f) f g y = Real.exp (-y)*secant s u v f y^n *
      HG.delta (BAP.slice s u v f e o w z y) (BAQ.chart s u v f g e o w z y) := by
  let r := scale s u v f*(T s y+offsetF s u v f)
  let A := H s u v f 0 y
  let B := r⁻¹ • HI.slice g (M f) y
  have hr : 0<r := mul_pos (scale_pos hf hk) (add_pos_of_pos_of_nonneg (T_pos s hy) hc)
  have ha : BL.shell A 0 r = HI.slice f (M f) y := by
    have hu := HG.shell_body f (scale_pos hf hk) hc 0 (MT.T_mem s hy)
    rw [BP.K_T] at hu
    exact hu
  have hb : BL.shell B 0 r = HI.slice g (M f) y := by
    simp only [BL.shell,B,zero_add]
    change r • (r⁻¹ • HI.slice g (M f) y) = _
    exact smul_inv_smul₀ hr.ne' _
  have hs' : secant s u v f y^n = M f*r^n := by
    rw [secant,model,BP.high,mul_pow,show r=scale s u v f*(T s y+offsetF s u v f) from rfl,
      mul_pow,←mul_assoc,scale_pow hf hn]
  rw [HI.gap_slice hf.M_eq.1 hf hg,BAP.slice,BAQ.chart,delta_chart he,hs']
  change HG.delta (HI.slice f (M f) y) (HI.slice g (M f) y) * _ =
    Real.exp (-y)*(M f*r^n) * HG.delta A B
  rw [← ha,← hb,HG.delta_shell A B 0 hr]
  ring

theorem reading (hn : 0<n) (hf : Law s f)
    (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f)
    (he : MeasurePreserving e volume volume) (hy : 0<y)
    (ht : -BAQ.shift s u v f D<y) (hg : BAQ.Matches s u v f g e o w z D a x) :
    HI.gap (M f) f g y = Real.exp (-y)*secant s u v f y^n *
      HG.delta (BAP.slice s u v f e o w z y) (BAQ.fit s u v f D a x y) := by
  rw [← hg.2.2.2.1 y hy ht,gap_chart hn hf hk hc he hy hg.1 o w z]

theorem residue_chart (hn : 0<n) (hf : Law s (F j))
    (hk : 0<slopeF s u v (F j)) (hc : 0≤offsetF s u v (F j))
    (he : MeasurePreserving e volume volume) (hy : 0<y) (o w z : Space n) :
    residue s u v F j y = Real.exp (-y)*secant s u v (F j) y^n *
      |volume.real (BAP.slice s u v (F j) e o w z y)-1| / rate s F j := by
  have hp : 0<secant s u v (F j) y :=
    mul_pos hk (add_pos_of_pos_of_nonneg (T_pos s hy) hc)
  rw [BAP.slice_vol he,residue_eq hn hf]
  simp only [JS.diff,abs_mul,abs_of_pos (Real.exp_pos _)]
  rw [← H_volume hf hn hk hc 0 hy,abs_sub_comm,
    show secant s u v (F j) y ^ n * volume.real (H s u v (F j) 0 y) - secant s u v (F j) y ^ n = secant s u v (F j) y ^ n * (volume.real (H s u v (F j) 0 y)-1) by ring,
    abs_mul,abs_of_pos (pow_pos hp _),mul_assoc]

end Planar.BAH