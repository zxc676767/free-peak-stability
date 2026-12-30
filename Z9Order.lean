import Z9WD
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology Classical
namespace Planar.Z9
open Z9S Z8L ND Dimension
set_option maxHeartbeats 1400000
variable {D P Q : Measure ℝ} {p q h k X : ℝ → ℝ} {a b m w t x y : ℝ}

def OrderedRatio (p k : ℝ → ℝ) := ∀ x y : ℝ, x ≤ y → k x * p y ≤ k y * p x

theorem OrderedRatio.cov (ho : OrderedRatio p k) (hx : Monotone X)
    (ip : Integrable p D) (ik : Integrable k D)
    (ix : Integrable (fun x => X x*p x) D) (iy : Integrable (fun x => X x*k x) D) :
    (∫ x, X x*p x ∂D)*(∫ y, k y ∂D) ≤ (∫ x, p x ∂D)*(∫ y, X y*k y ∂D) := by
  have e (x : ℝ) : (∫ y, X y*p y ∂D) * k x + (∫ y, k y ∂D) * (X x*p x) ≤
      (∫ y, p y ∂D) * (X x*k x) + (∫ y, X y*k y ∂D) * p x := by
    simp only [← integral_mul_const]
    rw [← integral_add (ix.mul_const _) (ik.mul_const _),
      ← integral_add (ip.mul_const _) (iy.mul_const _)]
    apply integral_mono ((ix.mul_const _).add (ik.mul_const _))
      ((ip.mul_const _).add (iy.mul_const _))
    intro y
    dsimp
    rcases le_total x y with h|h
    · linarith only [mul_nonneg (sub_nonneg.mpr (hx h)) (sub_nonneg.mpr (ho x y h))]
    linarith only [mul_nonneg (sub_nonneg.mpr (hx h)) (sub_nonneg.mpr (ho y x h))]
  have h := integral_mono (((ik.const_mul _).add (ix.const_mul _)))
    ((iy.const_mul _).add (ip.const_mul _)) (show _ ≤ _ from e)
  simp only [Pi.add_apply] at h
  rw [integral_add (ik.const_mul _) (ix.const_mul _),
    integral_add (iy.const_mul _) (ip.const_mul _)] at h
  simp only [integral_const_mul] at h
  linarith only [h]

theorem OrderedRatio.positive (hk : OrderedRatio p k) (hn : ∀ x, 0 ≤ p x) :
    OrderedRatio p (partP k) := by
  intro x y h
  unfold partP
  rw [max_mul_of_nonneg _ _ (hn y),max_mul_of_nonneg _ _ (hn x),zero_mul,zero_mul]
  exact max_le_max (hk x y h) le_rfl

theorem OrderedRatio.negative (hk : OrderedRatio p k) (hn : ∀ x, 0 ≤ p x) :
    OrderedRatio (partN k) p := by
  intro x y h
  unfold partN
  rw [mul_max_of_nonneg _ _ (hn x),mul_max_of_nonneg _ _ (hn y),mul_zero,mul_zero]
  exact max_le_max (by linarith only [hk x y h]) le_rfl

theorem equal_mass (hi : Integrable k D) (he : (∫ x, k x ∂D) = 0) :
    (∫ x, partP k x ∂D) = ∫ x, partN k x ∂D := by
  rw [← sub_eq_zero,← integral_sub (part_i hi).1 (part_i hi).2]
  simpa only [part_sub] using he

theorem OrderedRatio.cut (hk : OrderedRatio p k) (hp : ∀ x, 0 ≤ p x)
    (hz : ∀ x, k x < 0 → 0 < p x) (hx : Monotone X)
    (hm : Measurable k) (hi : Integrable k D) (he : (∫ x, k x ∂D) = 0) :
    ∃ t : ℝ, (∀ᵐ x ∂wt D (partN k), X x ≤ t) ∧ (∀ᵐ x ∂wt D (partP k), t ≤ X x) := by
  have hmass := equal_mass hi he
  by_cases e : (∫ x, partN k x ∂D) = 0
  · have h₁ := (integral_eq_zero_iff_of_nonneg nnn (part_i hi).2).mp e
    have h₂ := (integral_eq_zero_iff_of_nonneg pnn (part_i hi).1).mp (hmass.trans e)
    refine ⟨0,?_,?_⟩
    · exact (ae_withDensity_iff (nms hm).ennreal_ofReal).mpr (by
        filter_upwards [h₁] with x hx he; simp [hx] at he)
    exact (ae_withDensity_iff (pms hm).ennreal_ofReal).mpr (by
      filter_upwards [h₂] with x hx he; simp [hx] at he)
  have h₁ : ∃ x, k x < 0 := by
    by_contra! h
    exact e (by simp [partN,h])
  have h₂ : ∃ x, 0 < k x := by
    by_contra! h
    exact e (by rw [← hmass]; simp [partP,h])
  let S := X '' {x | k x < 0}
  have hn : S.Nonempty := ⟨_,h₁.choose,h₁.choose_spec,rfl⟩
  have hu (y : ℝ) (hy : 0 < k y) : X y ∈ upperBounds S := by
    rintro _ ⟨x,hx',rfl⟩
    apply hx
    by_contra! h
    exact not_lt_of_ge (hk y x h.le)
      (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hx') (hp _))
        (mul_pos hy (hz x hx')))
  refine ⟨sSup S,?_,?_⟩
  · filter_upwards [wt_ae (D:=D) (nms hm)] with x hx'
    have hs : k x < 0 := neg_pos.mp ((lt_max_iff.mp hx').resolve_right (lt_irrefl _))
    exact le_csSup ⟨_,hu _ h₂.choose_spec⟩ ⟨x,hs,rfl⟩
  filter_upwards [wt_ae (D:=D) (pms hm)] with x hx'
  exact csSup_le hn (hu _ ((lt_max_iff.mp hx').resolve_right (lt_irrefl _)))

end Planar.Z9
