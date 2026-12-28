import NKResult

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

open JS JGTV
variable {f : E → ℝ}

/-- Support along the outward normal of the bottom edge. -/
def wall (A : Set E) := sSup ((fun x:E => -x 0) '' A)

theorem wall_box (hc : 0≤c) (ht : 0≤t) (hd : 0<d) (u r : ℝ) :
    wall {x | d • x ∈ box u c t r} = r/d := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨vec (-(r/d)),?_,by simp⟩,?_⟩
  · simp only [mem_setOf_eq,mem_box,PiLp.smul_apply,smul_eq_mul,vec0,vec1,mul_neg,
      mul_div_cancel₀ _ hd.ne',neg_add_cancel,mul_zero,add_zero,mem_Icc]
    exact ⟨⟨le_rfl,ht⟩,le_rfl,add_nonneg ht hc⟩
  rintro _ ⟨x,hx,rfl⟩
  simp only [mem_setOf_eq,mem_box,PiLp.smul_apply,smul_eq_mul,mem_Icc] at hx
  change -x 0 ≤ r/d
  rw [le_div_iff₀ hd]
  linarith only [hx.1.1]

def width (s u y C : ℝ) := Real.sqrt (V₀ u*(T s y)^2 + (1+u)*C*T s y)

theorem anchor_width (hs : 0<1+2*s) (hu : 0<u) (hC : 0<C)
    (ha : 0<a) (hb : a<b) (hy : y=a ∨ y=b) :
    let f := lawFn s u ((1+u)*C)
    0<width s u y C ∧
    JGTV.scale s a b f * (T s y+offsetF s a b f) = width s u y C := by
  intro f
  have hγ : 0≤(1+u)*C := by positivity
  obtain ⟨hf,_,hl⟩ := LB.normalized hs hu hγ
  have h₁ := anchored_slope hs hu hγ ha hb
  have h₂ := JGTV.scale_pos hf h₁
  have h₃ := JS.offset_nn (profile_arc hf (by decide)) ha hb h₁
  change 0 ≤ offsetF s a b f at h₃
  change 0 < JGTV.scale s a b f at h₂
  have hy' : 0<y := hy.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ ha.trans hb)
  have hv : volume.real (H s a b f 0 y) = 1 := by
    obtain ⟨h,k⟩ := H_unit hf (by decide) ha hb h₁ 0
    rcases hy with rfl|rfl
    · exact h
    exact k
  have hpos := mul_pos h₂ (add_pos_of_pos_of_nonneg (T_pos s hy') h₃)
  have he := congrArg (fun A : Set E => volume.real A) (HG.shell_body f h₂ h₃ 0 (MT.T_mem s hy'))
  dsimp only at he
  rw [BP.K_T,show level f y = LB.slice u ((1+u)*C) (T s y) from hl y hy',
    slice_volume hu hγ (T_pos s hy').le,shell_vol _ _ hpos.le] at he
  unfold H at hv
  rw [hv,mul_one] at he
  unfold width
  rw [← he,Real.sqrt_sq hpos.le]
  exact ⟨hpos,rfl⟩

theorem wall_shift (hs : 0<1+2*s) (hu : 0<u) (hm : 0<m) (hC : 0<C)
    (ha : 0<a) (hb : a<b) (hy : y=a ∨ y=b) :
    wall (H s a b (lawFn s u ((1+u)*C)) 0 y) = 0 ∧
    wall (H s a b (shiftLaw s u C m) 0 y) =
      angle m C * T s y / width s u y C := by
  have hγ : 0≤(1+u)*C := by positivity
  obtain ⟨-,ho⟩ := tandem hs hu hm hC
  obtain ⟨h₁,h₂⟩ := anchor_width hs hu hC ha hb hy
  obtain ⟨hk,hc⟩ := ho.params ha hb
  have hy' : 0<y := hy.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ ha.trans hb)
  have hzero : level (lawFn s u ((1+u)*C)) y = box u ((1+u)*C) (T s y) 0 := by
    rw [(LB.normalized hs hu hγ).2.2 y hy',box,LP.move]
    have h0 : vec 0 = 0 := by ext i;fin_cases i <;> rfl
    simp [h0]
  have hshift : level (shiftLaw s u C m) y =
      box u ((1+u)*C) (T s y) (angle m C*T s y) :=
    (normalizedA hs (angle_ok hu hm hC) hγ).2.2 y hy'
  simp only [H,HG.body,BP.K_T,hk,hc,h₂,zero_add,hzero,hshift,wall_box hγ (T_pos s hy').le h₁,
    zero_div,and_self]

end Planar.NK
