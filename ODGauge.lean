import ODArea
import JGTVGauge
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

open JS LU JGTV ND Ref LK LP NA
variable {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}

variable {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}


open BL BP
theorem gauge_fit (hf : Law s f₀) (hs : 0<1+((2:ℕ):ℝ)*s)
    {W : Set (Space 2)} (hW : PR.Solid W) (h₀ : 0∈W) (p : Space 2)
    {d k : ℝ} (hk : 0<k)
    (he : M f₀ * Real.exp d * Real.exp (s*d)^2*k^2*volume.real W*BP.moment 2 (T s) 0=1) :
    ∃ g : Space 2 → ℝ, Law s g ∧ mean g = Center.mu 2 s ∧ M g=M f₀*Real.exp d ∧
      (∀ y, -d<y → HI.slice g (M f₀) y=coneLayer p W (k*(T s y+T (-s) d))) ∧
      (∀ y, y< -d → HI.slice g (M f₀) y=∅) := by
  let A := dilate W 0 k
  let B := dilate A 0 (Real.exp (s*d))
  have hB : PR.Solid B := (hW.dilation 0 hk).dilation 0 (Real.exp_pos _)
  have hA₀ : 0 ∈ A := ⟨0,h₀,by simp [hom]⟩
  have hB₀ : 0 ∈ B := ⟨0,hA₀,by simp [hom]⟩
  let m := M f₀*Real.exp d
  have hm : 0<m := mul_pos hf.M_eq.1 (Real.exp_pos _)
  have hv : m*volume.real B*BP.moment 2 (T s) 0 = 1 := by
    have h₁ (D : Set (Space 2)) (r : ℝ) (hr : 0<r) :
        volume.real (dilate D 0 r)=r^2*volume.real D := by
      simpa only [dilate,hom,smul_zero,add_zero,shell,zero_add] using shell_vol D 0 hr.le
    unfold B A m
    rw [h₁ _ _ (Real.exp_pos _),h₁ _ _ hk]
    simpa only [mul_assoc] using he
  let g := TD.gauge s m B p
  obtain ⟨hg,hM,he'⟩ := TD.gauge_law (by decide) hs hm hB hB₀ hv p
  have heq (y : ℝ) : M f₀*Real.exp (-y)=m*Real.exp (-(d+y)) := by
    rw [neg_add,Real.exp_add,Real.exp_neg d]
    unfold m
    field_simp;ring
  refine ⟨g,hg,he',hM,?_,?_⟩
  · intro y hy
    have hd : 0 < d+y := by linarith only [hy]
    have hslice : HI.slice g (M f₀) y = shell B p (T s (d+y)) := by
      ext x
      rw [HI.slice,mem_setOf_eq,heq]
      exact TD.level_gauge hm hB hB₀ hd
    rw [hslice,V.Free.shell_scale A p s d y]
    simp only [A,shell,coneLayer,dilate,image_image,hom,smul_zero,add_zero,smul_smul,BP.high,
      mul_comm (T s y+T (-s) d) k]
  intro y hy
  refine Set.eq_empty_iff_forall_not_mem.mpr ?_
  intro x hx
  rw [HI.slice,mem_setOf_eq,heq] at hx
  have hh : 1 < Real.exp (-(d+y)) := Real.one_lt_exp_iff.mpr (by linarith only [hy])
  exact (not_le.mpr (lt_mul_of_one_lt_right hm hh)) (hx.trans ((hg.M_eq.2 x).trans_eq hM))

end Planar.OD
