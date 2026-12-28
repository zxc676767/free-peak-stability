import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
namespace Planar.PL
variable {a b c x y t : ℝ} {A B C : Set ℝ} {f g h : ℝ → ℝ}

theorem affine_image (ha : 0 < a) (c : ℝ) (A : Set ℝ) :
    volume ((fun x => a*x+c) '' A) = ENNReal.ofReal a * volume A := by
  have he : (fun x => a*x+c) '' A =
      (fun x => x+(-c)) ⁻¹' ((fun x => a⁻¹*x) ⁻¹' A) := by
    ext y
    simp only [mem_preimage,mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [add_neg_cancel_right,inv_mul_cancel_left₀ ha.ne']
    intro h
    exact ⟨_,h,by rw [mul_inv_cancel_left₀ ha.ne',neg_add_cancel_right]⟩
  rw [he,measure_preimage_add_right,Real.volume_preimage_mul_left (inv_ne_zero ha.ne'),
    inv_inv,abs_of_pos ha]

/-- In one dimension two translates overlap only at a cut point. -/
theorem bm_compact (ha : 0 < a) (hb : 0 < b) (hA : IsCompact A) (hB : IsCompact B)
    (eA : A.Nonempty) (eB : B.Nonempty)
    (H : ∀ x ∈ A, ∀ y ∈ B, a*x+b*y ∈ C) :
    ENNReal.ofReal a * volume A + ENNReal.ofReal b * volume B ≤ volume C := by
  obtain ⟨x,hx⟩ := hA.exists_isGreatest eA
  obtain ⟨y,hy⟩ := hB.exists_isLeast eB
  let U := (fun z => a*z+b*y) '' A
  let V := (fun z => b*z+a*x) '' B
  have hu : U ⊆ C := by
    rintro _ ⟨z,hz,rfl⟩
    exact H z hz y hy.1
  have hv : V ⊆ C := by
    rintro _ ⟨z,hz,rfl⟩
    dsimp only
    rw [add_comm]
    exact H x hx.1 z hz
  have hi : U ∩ V ⊆ {a*x+b*y} := by
    rintro z ⟨⟨u,hu,rfl⟩,⟨v,hv,he⟩⟩
    change a*u+b*y = a*x+b*y
    dsimp only at he
    linarith [mul_le_mul_of_nonneg_left (hx.2 hu) ha.le,
      mul_le_mul_of_nonneg_left (hy.2 hv) hb.le]
  have hm : MeasurableSet V := (hB.image (by fun_prop : Continuous (fun z => b*z+a*x))).measurableSet
  have he := measure_union_add_inter (μ:=volume) (s:=U) hm
  rw [measure_mono_null hi (measure_singleton _),add_zero] at he
  rw [← affine_image ha (b*y),← affine_image hb (a*x),← he]
  exact measure_mono (union_subset hu hv)

end Planar.PL
