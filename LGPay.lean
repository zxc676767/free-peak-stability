import LFRadial
import LFFiber

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB.Patch
open Dimension ND Ref BP BL PR
variable {s c u t γ η L r B D d β H ρ α δ v : ℝ} {F : Set E} {p : ℝ → E}
  {z x : E} {i : Face}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

def tax (s B L γ : ℝ) := err B (scale B L) L γ s

theorem regular_pay (hF : IsCompact F) (hs : 0 < 1+2*s) (hg : 0 < γ)
    (hc : c ∈ Icc (-1:ℝ) 1) (M : Bounded u B η z) (hB : 0 < B)
    (hp : Ordinary s c β) (S : Strip u i p L L) :
    β*rate u i η z - tax s B L γ ≤
      ∫ h in Icc (-L) L, profile s c u γ η z F (p h) := by
  have he := fiber hF hs hg hc S M hB (right_mem_Ioc.mpr zero_lt_one) (one_mul _)
  simp only [one_smul,one_mul] at he
  exact sub_le_iff_le_add.mpr ((hp _ _).trans (he.trans (add_le_add le_rfl
    (part_at_one hB (div_pos hB S.pos) S.pos.le _ _))))

theorem wall_pay (hF : PR.Solid F) (h₀ : 0 ∈ F) (hs : 0 < 1+2*s) (hg : 0 < γ)
    (h1 : γ ≤ 1) (hc : c ∈ Icc (-1:ℝ) 1) (M : Bounded u B η z) (hB : 0 < B)
    (hp : Wall s c β) (S : Fine u δ L)
    {C : Set E} (hm : MeasurableSet C)
    (hz : ∀ r ∈ Ioc (0:ℝ) 1, ∀ h ∈ Icc (-L) L, r • bottom δ h ∈ C)
    (hi : Integrable (profile s c u γ η z F)) :
    (1-δ)*(β*rate u (false,0) η z - tax s B L γ) ≤
      ∫ x in C, profile s c u γ η z F x := by
  let d := rate u (false,0) η z
  let l := slope F (bottom δ) L γ
  have hl : Ray l := slope_ray hF.convex h₀ _ S.pos.le hg
  have hf := fee_ray_int hs c d hl.integrable
  obtain ⟨hp',he⟩ := part_int hg h1 B (scale B L) L s
  let J := fun r => fee s c d (l r) - part B (scale B L) L γ s r
  have hj : Integrable J unit := hf.sub hp'
  have hval : β*d-tax s B L γ ≤ ∫ r, J r ∂unit := by
    unfold J tax
    rw [integral_sub hf hp',he]
    exact sub_le_sub (hp d l hl) le_rfl
  have hv : 0 < 1-δ := by linarith [S.small]
  refine (mul_le_mul_of_nonneg_left hval hv.le).trans (fan hi
    (fun x => (profile_bounds hF.compact hs hg hc u η z x).1) hm hv hz hj ?_)
  intro r hr
  have hbase : r*base (false,0) = base (false,0) := by simp [base]
  exact sub_le_iff_le_add.mpr (fiber hF.compact hs hg hc S.on_bottom M hB hr hbase)
end Planar.LB.Patch
