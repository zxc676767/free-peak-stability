import JDBodies
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JD

variable {P Y : Type*} [MeasurableSpace P] [MeasurableSpace Y]
  {σ : Measure P} {τ : Measure Y} [IsFiniteMeasure σ] [IsProbabilityMeasure τ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Product
namespace Fields
variable (A : Fields σ τ E)

variable (l : Test (P × Y))

omit [IsFiniteMeasure σ] [IsProbabilityMeasure τ] in
theorem weight_bound {f : C(E,ℝ)} {ε : ℝ} (h : ∀ x, |f (A.ω x)| ≤ ε) :
    ‖A.weight f‖ ≤ ‖A.D‖*ε := by
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,← integral_mul_const]
  refine integral_mono_ae (L1.integrable_coeFn _).norm
    ((L1.integrable_coeFn _).norm.mul_const _) ?_
  have he : ⇑(A.weight f) =ᵐ[σ] _ := (A.weight_int f).coeFn_toL1
  filter_upwards [he] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)

theorem pair_bound {f : C(E,ℝ)} {ε : ℝ} (h : ∀ x, |f (A.ω x)| ≤ ε) :
    |A.data.pairing l f| ≤ A.r*(‖A.B‖*(‖A.D‖*ε)) := by
  change |A.r*l.eval (σ.prod τ) (A.B (A.weight f))| ≤ _
  rw [abs_mul,abs_of_pos A.hr]
  exact mul_le_mul_of_nonneg_left (((l.bound _).trans (A.B.le_opNorm _)).trans
    (mul_le_mul_of_nonneg_left (A.weight_bound h) (norm_nonneg _))) A.hr.le

/-- One may restrict the polar test to finite maxima from any fixed
dense set of linear forms. This includes rational coordinate forms. -/
theorem finite_polar {D : Set (E →L[ℝ] ℝ)} (hd : Dense D) {a : ℝ} (ha : 0 ≤ a) :
    Polar A.e (A.data.pairing l) a ↔
      ∀ f, FiniteMax D f → 0 ≤ A.data.pairing l f + a*f A.e := by
  refine ⟨fun h f hf => h.2 _ hf.support,fun h => ⟨ha,fun f hf => ?_⟩⟩
  by_contra! hc
  let R := A.r*‖A.B‖*‖A.D‖+a
  have hr : 0 < R+1 := by
    have h' := A.hr
    unfold R
    positivity
  let ε := -(A.data.pairing l f + a*f A.e)/(R+1)
  have he : 0 < ε := div_pos (neg_pos.mpr hc) hr
  obtain ⟨K,hK,hw⟩ := A.compact
  obtain ⟨g,hg,hfg⟩ := finite_approx hd hf (hK.insert A.e) ⟨A.e,mem_insert _ _⟩ he
  have hp := A.pair_bound l (f:=f-g) (ε:=ε)
    (fun x => hfg _ (mem_insert_of_mem _ (hw x)))
  rw [map_sub] at hp
  have hb := mul_le_mul_of_nonneg_left
    (abs_le'.mp (hfg A.e (mem_insert _ _))).2 ha
  have eq : ε*(R+1) = -(A.data.pairing l f + a*f A.e) :=
    div_mul_cancel₀ _ hr.ne'
  unfold R at eq
  linarith only [he,eq,h g hg,(abs_le'.mp hp).2,hb]

theorem unique_multiplier {a b : ℝ} (ha : A.valid l a) (hb : A.valid l b) : a = b :=
  (((A.valid_iff l a).mpr ha).2.maximum A.ne).unique
    (((A.valid_iff l b).mpr hb).2.maximum A.ne)

end Fields
end Product
end Planar.JD

