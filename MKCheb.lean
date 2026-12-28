import MKCombo
import MKEdges

/-! The transformed tests form a continuous complete Chebyshev system on the closed compact interval. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

variable {j i : ℕ} {w : ℝ → ℝ} {η : ℕ → ℝ → ℝ}

theorem dual_cont (h : System I 1 w η k) (hi : i ≤ k) :
    ContinuousOn (dualTests I w η i) (Icc 0 (lastPoint I)) :=
  (transform_cont h.dom ((h.cont i hi).mul h.wc) (test_weight h hi)).div
      (transform_cont h.dom h.wc (unit_weight h))
      (fun _ hx => (transform_pos h.dom h.wc (unit_weight h) h.wp hx).ne')

theorem dual_zeros (h : System I 1 w η k) (hj : j ≤ k)
    (c : Fin (j+1) → ℝ) (hc : c ≠ 0) :
    Zeros (Icc 0 (lastPoint I)) (combo (dualTests I w η) c) j := by
  obtain ⟨hg,hi⟩ := coeff_reg h hj c
  have hz : Zeros I (fun t => combo η c t*w t) j := by
    intro A hA
    refine h.cheb j hj c hc A ?_
    intro t ht
    obtain ⟨ht',he⟩ := hA _ ht
    exact ⟨ht',(mul_eq_zero.mp he).resolve_right (h.wp t ht').ne'⟩
  intro A hA
  apply transform_zeros h.dom hg hi hz A
  intro x hx
  obtain ⟨hx',he⟩ := hA _ hx
  rw [transform_combo h hj c hx'] at he
  exact ⟨hx',(div_eq_zero_iff.mp he).resolve_right
    (transform_pos h.dom h.wc (unit_weight h) h.wp hx').ne'⟩

theorem dual_interior (hd : Dom I) (w : ℝ → ℝ) (η : ℕ → ℝ → ℝ) (i : ℕ) (hx : x ∈ I) :
    dualTests I w η i (squash x) = H I (fun t => η i t*w t) x / H I w x := by
  rw [dualTests,transform_mid hd _ (squash_mem hd hx),transform_mid hd w (squash_mem hd hx),
    unsquash_squash (hd.pos _ hx),div_div_div_cancel_right₀ (squash_pos (hd.pos _ hx)).ne']

theorem dual_endpoints (hd : Dom I) (w : ℝ → ℝ) (η : ℕ → ℝ → ℝ) (i : ℕ) :
    dualTests I w η i 0 = (∫ t in I, η i t*w t) / (∫ t in I,w t) ∧
    dualTests I w η i (lastPoint I) =
      (∫ t in I,η i t*w t*t) / (∫ t in I,w t*t) := by
  rw [dualTests,transform_zero hd,transform_zero hd,dualTests,transform_last hd,transform_last hd,
    div_div_div_cancel_right₀ (last_pos hd).ne']
  exact ⟨rfl,rfl⟩

theorem transformed_chebyshev (h : System I 1 w η k) :
    let J := Icc 0 (lastPoint I)
    let e := dualTests I w η
    (∀ x ∈ J, e 0 x = 1) ∧ (∀ i ≤ k, ContinuousOn (e i) J) ∧
    ∀ j ≤ k, ∀ c : Fin (j+1) → ℝ, c ≠ 0 → Zeros J (combo e c) j :=
  ⟨fun _ hx => dual_unit h hx,fun _ hi => dual_cont h hi,fun _ hj c hc => dual_zeros h hj c hc⟩

end Planar.MT

