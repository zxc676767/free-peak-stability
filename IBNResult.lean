import OWSequence
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IBN
open Dimension JS LU ND OP

variable {n : ℕ} {s u v : ℝ} {f : Space n → ℝ} {a : ℝ}

def anchor (a : ℝ) (o w z : Space n) :=
  (1-a)⁻¹ • (o+w-z+a • (w+z-o))

theorem normalized_nesting (hf : Law s f) (huv : u<v) (ha : a∈Ioo (0:ℝ) 1)
    (he : rad f v*a=rad f u) (e : Space n ≃L[ℝ] Space n) (o w z : Space n) :
    ∀ x∈move (normalized f u e o) w z,
      a • x + (1-a) • anchor a o w z ∈ move (normalized f v e o) (-w) z := by
  intro x hx
  change w+(z+x) ∈ normalized f u e o at hx
  obtain ⟨y,hy,hy'⟩ := hx
  change rad f u • y ∈ level f u at hy
  change o+e y=w+(z+x) at hy'
  change -w+(z+(a • x+(1-a) • anchor a o w z)) ∈ normalized f v e o
  refine ⟨a • y,?_,?_⟩
  · change rad f v • (a • y) ∈ level f v
    rw [smul_smul,he]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg huv.le))
      hf.M_eq.1.le).trans hy
  have hy'' : e y = w+z+x-o := by
    rw [add_assoc w,←hy']
    abel
  rw [LT.aff,map_smul,hy'',anchor,smul_inv_smul₀ (sub_pos.mpr ha.2).ne',
    smul_sub,smul_add,smul_add,smul_sub,smul_add]
  abel

theorem ratio_eq (hf : Law s f) (ha : 0 < profile s f u / profile s f v) :
    rad f v * (profile s f u / profile s f v) = rad f u := by
  have he (t : ℝ) : profile s f t = (M f)^(1/(n:ℝ))*rad f t := by
    rw [profile,Function.comp_apply,BP.radius,BP.K_T,
      Real.mul_rpow hf.M_eq.1.le measureReal_nonneg]
    rfl
  have hne : profile s f v ≠ 0 := by
    intro h
    simp [h] at ha
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hf.M_eq.1 (1/(n:ℝ))).ne'
  rw [← mul_assoc,← he v,← he u,mul_div_cancel₀ _ hne]

theorem nesting {n : ℕ} {s u v : ℝ} {F : ℕ → Space n → ℝ}
    (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s))
    (e : ℕ → Space n ≃L[ℝ] Space n) (o w : ℕ → Space n) (z : Space n) :
    ∃ (a : ℕ → ℝ) (Z : ℕ → Space n), Tendsto a atTop (𝓝 (Ref.T s u / Ref.T s v)) ∧
      ∀ᶠ j in atTop, a j ∈ Ioo (0:ℝ) 1 ∧
        ∀ x∈move (normalized (F j) u (e j) (o j)) (w j) z,
          a j • x + (1-a j) • Z j ∈ move (normalized (F j) v (e j) (o j)) (-w j) z := by
  let a := fun j => profile s (F j) u / profile s (F j) v
  have hu := Ref.T_pos s h.lo
  have hv := Ref.T_pos s (h.lo.trans h.hi)
  have ht := target_pos hs
  have he := ((profile_limit hn hs h.lo).comp hf).div
    ((profile_limit hn hs (h.lo.trans h.hi)).comp hf) (mul_pos ht hv).ne'
  rw [mul_div_mul_left _ _ ht.ne'] at he
  have hl : Tendsto a atTop (𝓝 (Ref.T s u / Ref.T s v)) := he
  have hr : Ref.T s u / Ref.T s v ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hu hv,(div_lt_one hv).mpr (Ref.T_strict s h.hi)⟩
  refine ⟨a,fun j => anchor (a j) (o j) (w j) z,hl,?_⟩
  filter_upwards [hf.eventually (near_data n s),hl.eventually (isOpen_Ioo.mem_nhds hr)]
    with j hj ha
  exact ⟨ha,normalized_nesting hj.1 h.hi ha (ratio_eq hj.1 ha.1) (e j) (o j) (w j) z⟩

end Planar.IBN
