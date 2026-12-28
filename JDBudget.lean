import JDGlobal
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JD


variable {F ε e : ℕ → ℝ} {C : ℝ}

def quotient (F e : ℕ → ℝ) (j : ℕ) := F j / Real.sqrt (e j)

/-- Equality under a budget, allowing individual zero deficits.
The geometric rigidity input at zero is hzero. -/
theorem budget (hC : 0 < C) (he : ∀ j, 0 ≤ e j)
    (hε : ∀ j, 0 < ε j) (hcap : ∀ j, e j ≤ ε j)
    (hzero : ∀ j, e j = 0 → F j = 0)
    (hu : ∀ b > C, ∀ᶠ j in atTop, quotient F e j < b) :
    Tendsto (quotient F ε) atTop (𝓝 C) ↔
      Tendsto (fun j => e j/ε j) atTop (𝓝 1) ∧
      Tendsto (quotient F e) atTop (𝓝 C) := by
  let w := fun j => Real.sqrt (e j/ε j)
  have hw (j) : 0 ≤ w j ∧ w j ≤ 1 :=
    ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr ((div_le_one (hε j)).mpr (hcap j))⟩
  have hid (j) : quotient F ε j = quotient F e j * w j := by
    by_cases hj : e j = 0
    · simp [quotient,hzero j hj]
    have hp := Real.sqrt_pos_of_pos (lt_of_le_of_ne (he j) (Ne.symm hj))
    unfold quotient w
    rw [Real.sqrt_div (he j)]
    field_simp
  constructor
  · intro h
    have ht : Tendsto (quotient F e) atTop (𝓝 C) := by
      rw [tendsto_order]
      refine ⟨fun b hb => ?_,hu⟩
      filter_upwards [h.eventually (lt_mem_nhds hb),h.eventually (lt_mem_nhds hC)]
        with j hj hj'
      rw [hid] at hj hj'
      have hp : 0 < quotient F e j := pos_of_mul_pos_left hj' (hw j).1
      exact lt_of_lt_of_le hj (mul_le_of_le_one_right hp.le (hw j).2)
    have ht' := h.div ht hC.ne'
    rw [div_self hC.ne'] at ht'
    have hs : Tendsto w atTop (𝓝 1) := by
      refine ht'.congr' ?_
      filter_upwards [ht.eventually (lt_mem_nhds hC)] with j hj
      rw [Pi.div_apply,hid,mul_div_cancel_left₀ _ hj.ne']
    have ht'' := hs.pow 2
    rw [one_pow] at ht''
    exact ⟨ht''.congr' (Eventually.of_forall fun j =>
      Real.sq_sqrt (div_nonneg (he j) (hε j).le)),ht⟩
  · rintro ⟨hq,h⟩
    have ht := h.mul hq.sqrt
    rw [Real.sqrt_one,mul_one] at ht
    exact ht.congr' (Eventually.of_forall fun j => (hid j).symm)

theorem positive_deficits (hε : ∀ j, 0 < ε j)
    (h : Tendsto (fun j => e j/ε j) atTop (𝓝 1)) : ∀ᶠ j in atTop, 0 < e j := by
  filter_upwards [h.eventually (lt_mem_nhds zero_lt_one)] with j hj
  exact (div_pos_iff_of_pos_right (hε j)).mp hj

theorem eventual_subseq {p : ℕ → Prop}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ j, p (φ j)) : ∀ᶠ j in atTop, p j := by
  by_contra! h'
  obtain ⟨φ,hφ,hφ'⟩ := exists_seq_forall_of_frequently (not_eventually.mp h')
  obtain ⟨ψ,_,hψ⟩ := strictMono_subseq_of_tendsto_atTop hφ
  obtain ⟨j,hj⟩ := h (φ ∘ ψ) hψ
  exact hφ' (ψ j) hj

end Planar.JD

