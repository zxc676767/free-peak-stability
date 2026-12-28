import XSBase
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XS
open Dimension ND Ref BP BL PR LB
variable {s u γ m a b d r t y c p D η τ C : ℝ} {f g : E → ℝ} {x z : E}
  {A : Set KG.E} {S : KG.Profile A} {K X : Set E} {U V₁ : ℝ → ℝ}

structure Tile (s : ℝ) (A : Set KG.E) (γ : ℝ) (f : E → ℝ) : Prop where
  law : Law s f
  levels : ∀ y≥0, level f y = body A γ (T s y)

theorem area (S : KG.Profile A) (hv : volume.real A=1) (hg : 0≤γ) (ht : 0<t) :
    volume.real (body A γ t)=V₀ 1*t^2+(S.width*γ)*t := by
  have hc := S.compact.add (PX.vertical_body (div_nonneg hg ht.le)).compact
  have he := PX.vertical_mixed S (div_nonneg hg ht.le)
  rw [KL.mixed,hv,PX.vertical_vol] at he
  rw [body_eq A γ ht.le,show t • A+PX.vertical γ=t • (A+PX.vertical (γ/t)) by
      simpa only [mul_one,one_smul,mul_div_cancel₀ _ ht.ne'] using
        (scale_layer (A:=A) ht (γ/t) 1),
    dilation,shell_vol _ _ ht.le,vol_pull hc]
  have he' : volume.real (A+PX.vertical (γ/t))=1+S.width*(γ/t) := by linarith only [he]
  rw [he',V₀]
  field_simp
  ring

theorem Tile.peak (h : Tile s A γ f) (hs : 0<1+2*s) (S : KG.Profile A)
    (hv : volume.real A=1) (hg : 0≤γ) : M f=1/mass s 1 (S.width*γ) := by
  have hp := mul_nonneg S.pos.le hg
  apply (eq_div_iff (LB.mass_pos hs one_pos hp).ne').mpr
  rw [← area_moment hs one_pos hp,← integral_const_mul]
  nth_rw 2 [← JGTV.lift_mass h.law]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro y hy
  have ht := T_pos s (show 0<y from hy)
  dsimp only
  rw [V.lift,CX.p,CX.tilt_info h.law,h.levels y (show 0<y from hy).le,
    area S hv hg ht,slice_volume one_pos hp ht.le]
  ring

theorem Tile.gap (h : Tile s A γ f) (hs : 0<1+2*s) (S : KG.Profile A)
    (hv : volume.real A=1) (hg : 0≤γ) :
    V.errorV s f=((S.width*γ)/(2+(1+2*s)*(S.width*γ)))^2 := by
  have hp := mul_nonneg S.pos.le hg
  obtain ⟨hf,_,hl⟩ := normalized hs one_pos hp
  have hu (y : ℝ) (hy : 0<y) :
      volume.real (level f y)=1*volume.real (level (lawFn s 1 (S.width*γ)) y) := by
    rw [h.levels y hy.le,area S hv hg (T_pos s hy),one_mul,hl _ hy,slice_volume one_pos hp (T_pos s hy).le]
  have h₁ : V.errorV s f = V.errorV s (lawFn s 1 (S.width*γ)) := by
    rw [(FG.volume_rules (P:=fun y => volume.real (level (lawFn s 1 (S.width*γ)) y))
      (by decide) (adm hs) h.law hu).2,(FG.volume_rules (V₀:=1)
      (P:=fun y => volume.real (level (lawFn s 1 (S.width*γ)) y))
      (by decide) (adm hs) hf (fun _ _ => (one_mul _).symm)).2]
  rw [h₁,LB.exact_gap hs one_pos hp,show V₀ 1=1 by norm_num [V₀],div_one]

end Planar.XS
