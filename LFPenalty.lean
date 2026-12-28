import LDProb
import LFWindow

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB.Patch
open Dimension ND Ref BP BL PR
variable {s c u t γ η L r B D d β H ρ α δ v : ℝ} {F : Set E} {p : ℝ → E}
  {z x : E} {i : Face}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

def err (B D L γ s : ℝ) :=
  2*(B+D*L) * (Real.sqrt γ + D*Real.sqrt γ / FG.J 1 s 0)

def part (B D L γ s r : ℝ) :=
  2*(B+D*L) * ((if r ≤ Real.sqrt γ then 1 else 0) + D*Real.sqrt γ / FG.J 1 s 0)

def pen (B D L γ s r t : ℝ) :=
  2*(B+D*L) * ((if r ≤ Real.sqrt γ then 1 else 0)*pdf s t +
    D*Real.sqrt γ / FG.J 1 s 0 * JW.pdf 0 t)

theorem err_limit (B D L s : ℝ) : Tendsto (fun γ => err B D L γ s) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun γ => err B D L γ s) := by unfold err;fun_prop
  simpa [err] using (h.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem pen_int (hs : 0<1+2*s) (B D L γ r : ℝ) :
    Integrable (pen B D L γ s r) pos ∧
      (∫ t, pen B D L γ s r t ∂pos) = part B D L γ s r := by
  have hu := (pdf_int hs).const_mul (if r ≤ Real.sqrt γ then (1:ℝ) else 0)
  have hv : Integrable (JW.pdf 0) pos := JW.pdf_int 0
  have hw := hv.const_mul (D*Real.sqrt γ/FG.J 1 s 0)
  have he : (∫ t,JW.pdf 0 t ∂pos)=1 := JW.pdf_mass 0
  refine ⟨(hu.add hw).const_mul _,?_⟩
  unfold pen part
  rw [integral_const_mul,integral_add hu hw,integral_const_mul,integral_const_mul,he,pdf_mass hs,
    mul_one,mul_one]

theorem part_int (_hg : 0 < γ) (h1 : γ ≤ 1) (B D L s : ℝ) :
    Integrable (part B D L γ s) unit ∧
      (∫ r, part B D L γ s r ∂unit) = err B D L γ s := by
  let f := (Iic (Real.sqrt γ)).indicator (fun _ => (1:ℝ))
  have hi : Integrable f unit := (integrable_const _).indicator measurableSet_Iic
  have he : (∫ r, f r ∂unit) = Real.sqrt γ := by
    have ht := Real.sqrt_le_one.mpr h1
    have h : Ioc (0:ℝ) 1 ∩ Iic (Real.sqrt γ) = Ioc 0 (Real.sqrt γ) := by
      ext r
      exact ⟨fun w => ⟨w.1.1,w.2⟩,fun w => ⟨⟨w.1,w.2.trans ht⟩,w.2⟩⟩
    unfold unit JW.unit f
    rw [setIntegral_indicator measurableSet_Iic,h,setIntegral_const,
      Real.volume_real_Ioc,sub_zero,max_eq_left (Real.sqrt_nonneg _),smul_eq_mul,mul_one]
  have hc := integrable_const (μ:=unit) (D*Real.sqrt γ / FG.J 1 s 0)
  refine ⟨(hi.add hc).const_mul _,?_⟩
  change (∫ r, 2*(B+D*L)*(f r+D*Real.sqrt γ/FG.J 1 s 0) ∂unit) = _
  rw [integral_const_mul,integral_add hi hc,he]
  simp [unit,JW.unit,Real.volume_real_Ioc,err]

theorem part_at_one (hB : 0 < B) (hD : 0 < D) (hL : 0 ≤ L) (s γ : ℝ) :
    part B D L γ s 1 ≤ err B D L γ s := by
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity : 0 ≤ 2*(B+D*L))
  split
  · assumption
  exact Real.sqrt_nonneg _
end Planar.LB.Patch
