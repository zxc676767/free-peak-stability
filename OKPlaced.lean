import OKAdaptive

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

structure Placed (s u γ : ℝ) (v : E) (f : E → ℝ) : Prop where
  law : Law s f
  vertex : v ∈ LB.slice u 0 1
  levels : ∀ y>0, level f y = LP.move (T s y • v) (LB.slice u γ (T s y))

theorem Placed.peak (h : Placed s u γ v f) (hs : 0<1+2*s) (hu : 0<u) (hg : 0≤γ) :
    M f = 1/LB.mass s u γ := by
  apply (eq_div_iff (LB.mass_pos hs hu hg).ne').mpr
  rw [← area_moment hs hu hg,← integral_const_mul,← JGTV.lift_mass h.law]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro y hy
  dsimp only
  rw [V.lift,CX.p,CX.tilt_info h.law,h.levels y hy,LP.move_vol]
  ring

theorem Placed.gap (h : Placed s u γ v f) (hs : 0<1+2*s) (hu : 0<u) (hg : 0≤γ) :
    V.errorV s f = gap s u γ := by
  have hp := vol_pos hu
  have ha := adm hs
  obtain ⟨hf,_,hl⟩ := normalized hs hu hg
  have hv (y : ℝ) (hy : 0 < y) :
      volume.real (level f y) = V₀ u*((T s y+γ/V₀ u)*(T s y)^1) := by
    rw [h.levels y hy,LP.move_vol,slice_volume hu hg (T_pos s hy).le]
    field_simp
    ring
  have hv' (y : ℝ) (hy : 0 < y) :
      volume.real (level (lawFn s u γ) y) = V₀ u*((T s y+γ/V₀ u)*(T s y)^1) := by
    rw [hl y hy,← hv y hy,h.levels y hy,LP.move_vol]
  rw [_root_.Planar.OK.gap,(FG.volume_rules (P:=fun y => (T s y+γ/V₀ u)*(T s y)^1)
    (by decide) ha h.law hv).2,(FG.volume_rules (P:=fun y => (T s y+γ/V₀ u)*(T s y)^1)
    (by decide) ha hf hv').2]

theorem shifted_dist (W : Set E) (hw : Solid W) (v : E) :
    Solid (LP.move v W) := by
  simpa [LP.move,sub_eq_add_neg,add_comm _ (-v)] using hw.translate (-v)

theorem moved_shell (W : Set E) (z v : E) (t c : ℝ) :
    shell (LP.move v W) (z+c • v) (t+c)=LP.move (t • v) (shell W z (t+c)) := by
  unfold shell LP.move
  rw [image_image,image_image]
  apply congrArg (fun f : E → E => f '' W)
  funext x
  dsimp only
  simp only [smul_sub,add_smul]
  abel

theorem moved_bal (U W : Set E) (v : E) (q : ℝ) :
    bal q (LP.move v U) (LP.move v W)=bal q U W := by
  have hm (U W : Set E) : LP.move v U \ LP.move v W=LP.move v (U \ W) := by
    rw [LP.move,LP.move,LP.move,image_diff (fun _ _ h => sub_left_inj.mp h)]
  rw [bal,bal,HG.delta,HG.delta,hm,hm]
  simp only [LP.move_vol]

end Planar.OK
