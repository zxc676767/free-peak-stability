import LFPlane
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

def bottom (δ : ℝ) (h : ℝ) := point h (1-δ)
def top (y h : ℝ) := point (1-h) y
def left (q h : ℝ) := point q h
def right (u q h : ℝ) := point q (1+(u-1)*q-h)

def width (u δ : ℝ) := δ/(4*(1+|u-1|))

structure Fine (u δ L : ℝ) : Prop where
  pos : 0 < L
  small : 3*δ ≤ 1
  taper : 3*δ ≤ u
  bound : 4*L ≤ δ
  bound' : 4*(|u-1| * L) ≤ δ

theorem fine (hδ : 0 < δ) (hs : 3*δ ≤ 1) (ht : 3*δ ≤ u) : Fine u δ (width u δ) := by
  have hp := abs_nonneg (u-1)
  refine ⟨by unfold width;positivity,hs,ht,?_,?_⟩
  · unfold width
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg hp hδ.le]
  unfold width
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem Fine.posD (h : Fine u δ L) : 0 < δ := by linarith only [h.pos,h.bound]
theorem Fine.low (h : Fine u δ L) : L ≤ 1 := by linarith only [h.bound,h.small]
theorem Fine.tilt (h : Fine u δ L) {y : ℝ} (hy : y ∈ Icc (-L) L) :
    |(u-1)*y| ≤ δ/4 := by
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg _)).trans ?_
  linarith only [h.bound']

theorem Fine.span (h : Fine u δ L) {q : ℝ} (hq : q ∈ Icc δ (1-δ)) :
    3*δ ≤ 1+(u-1)*q := by
  have hp : 0 ≤ q := h.posD.le.trans hq.1
  have hv : q ≤ 1 := hq.2.trans (sub_le_self _ h.posD.le)
  linarith only [mul_nonneg (sub_nonneg.mpr h.taper) hp,
    mul_nonneg (sub_nonneg.mpr h.small) (sub_nonneg.mpr hv)]

theorem Fine.on_bottom (h : Fine u δ L) :
    Strip u (false,0) (bottom δ) L L := by
  refine ⟨h.pos,h.low,le_rfl,fun y _ => by simp [outer,base,bottom],?_,by unfold bottom;fun_prop⟩
  intro y hy j hj
  have hm := abs_le.mp (h.tilt hy)
  rcases j with ⟨a,b⟩
  cases a <;> fin_cases b <;> norm_num [outer,base,bottom] at hj ⊢
  all_goals try change L ≤ point _ _ 1; rw [snd]
  all_goals linarith [h.bound,h.small,h.pos,hy.1,hy.2]

theorem Fine.on_top (h : Fine u δ L) {q : ℝ} (hq : q ∈ Icc δ (u-δ)) :
    Strip u (true,0) (top q) L L := by
  refine ⟨h.pos,h.low,le_rfl,fun y _ => by simp [outer,base,top],?_,by unfold top;fun_prop⟩
  intro y hy j hj
  have hm := abs_le.mp (h.tilt hy)
  rcases j with ⟨a,b⟩
  cases a <;> fin_cases b <;> norm_num [outer,base,top] at hj ⊢
  all_goals try change L ≤ point _ _ 0; rw [fst]
  all_goals try change L ≤ point _ _ 1; rw [snd]
  all_goals linarith [h.bound,h.small,h.pos,hy.1,hy.2,hq.1,hq.2]

theorem Fine.on_left (h : Fine u δ L) {q : ℝ} (hq : q ∈ Icc δ (1-δ)) :
    Strip u (false,1) (left q) L L := by
  refine ⟨h.pos,h.low,le_rfl,fun y _ => by simp [outer,base,left],?_,by unfold left;fun_prop⟩
  intro y hy j hj
  have hm := h.span hq
  rcases j with ⟨a,b⟩
  cases a <;> fin_cases b <;> norm_num [outer,base,left] at hj ⊢
  all_goals try change L ≤ point _ _ 0; rw [fst]
  all_goals linarith [h.bound,h.small,h.pos,hy.1,hy.2,hq.1,hq.2]

theorem Fine.on_right (h : Fine u δ L) {q : ℝ} (hq : q ∈ Icc δ (1-δ)) :
    Strip u (true,1) (right u q) L L := by
  refine ⟨h.pos,h.low,le_rfl,fun y _ => by simp [outer,base,right];ring,?_,by unfold right;fun_prop⟩
  intro y hy j hj
  have hm := h.span hq
  rcases j with ⟨a,b⟩
  cases a <;> fin_cases b <;> norm_num [outer,base,right] at hj ⊢
  all_goals try change L ≤ point _ _ 0; rw [fst]
  all_goals try change L ≤ point _ _ 1; rw [snd]
  all_goals linarith [h.bound,h.small,h.pos,hy.1,hy.2,hq.1,hq.2]

end Planar.LB.Patch
