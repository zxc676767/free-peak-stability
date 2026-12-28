import BAQGauge
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBD
open Dimension ND Ref BL HI HG JGTV
variable {n : ℕ} {s a r δ c y : ℝ} {W : Set (Space n)} {p : Space n}
  {f g : Space n → ℝ}

theorem rescale (hc : 0<c) (a y : ℝ) (g : Space n → ℝ) :
    HI.slice (c⁻¹ • g) a y = HI.slice g (a/c⁻¹) y := by
  ext x
  change a * Real.exp (-y) ≤ c⁻¹*g x ↔ a/c⁻¹ * Real.exp (-y) ≤ g x
  rw [div_mul_eq_mul_div,div_le_iff₀ (inv_pos.mpr hc),mul_comm (g x)]

open BP in
theorem trial (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hW : PR.Solid W) (h₀ : 0∈W) (p : Space n) (δ : ℝ) :
    ∃ (c : ℝ) (g : Space n → ℝ), 0<c ∧ Law s g ∧ mean g = Center.mu n s ∧
      M g=c*M f*Real.exp δ ∧
      (∀ y, -δ<y → HI.slice (c⁻¹ • g) (M f) y=shell W p (T s y+T (-s) δ)) ∧
      (∀ y, y< -δ → HI.slice (c⁻¹ • g) (M f) y=∅) := by
  let B := dilate W 0 (Real.exp (s*δ))
  have hB : PR.Solid B := hW.dilation 0 (Real.exp_pos _)
  have hB₀ : 0∈B := ⟨0,h₀,by simp [hom]⟩
  let m := M f*Real.exp δ
  let c := (m*volume.real B*BP.moment n (T s) 0)⁻¹
  have hm : 0<m := mul_pos hf.M_eq.1 (Real.exp_pos _)
  have hD := mul_pos (mul_pos hm hB.pos) (mass_pos (T_arc s) hs)
  have hc : 0<c := inv_pos.mpr hD
  have hv : c*m*volume.real B*BP.moment n (T s) 0 = 1 := by
    rw [mul_assoc,mul_assoc,←mul_assoc m]
    exact inv_mul_cancel₀ hD.ne'
  let g := TD.gauge s (c*m) B p
  have hcm := mul_pos hc hm
  obtain ⟨hg,hM,he⟩ := TD.gauge_law hn hs hcm hB hB₀ hv p
  have heq (y : ℝ) : M f/c⁻¹*Real.exp (-y)=c*m*Real.exp (-(δ+y)) := by
    rw [neg_add,Real.exp_add,Real.exp_neg δ]
    unfold m
    field_simp
    ring
  refine ⟨c,g,hc,hg,he,hM.trans (mul_assoc _ _ _).symm,?_,?_⟩
  · intro y hy
    have hd : 0 < δ+y := by linarith only [hy]
    have hslice : HI.slice g (M f/c⁻¹) y = shell B p (T s (δ+y)) := by
      ext x
      rw [HI.slice,mem_setOf_eq,heq]
      exact TD.level_gauge hcm hB hB₀ hd
    rw [rescale hc,hslice,V.Free.shell_scale W p s δ y]
    rfl
  intro y hy
  rw [rescale hc]
  refine Set.eq_empty_iff_forall_not_mem.mpr ?_
  intro x hx
  rw [HI.slice,mem_setOf_eq,heq] at hx
  have hh : 1 < Real.exp (-(δ+y)) := Real.one_lt_exp_iff.mpr (by linarith only [hy])
  exact (not_le.mpr (lt_mul_of_one_lt_right hcm hh)) (hx.trans ((hg.M_eq.2 x).trans_eq hM))

end Planar.BBD

