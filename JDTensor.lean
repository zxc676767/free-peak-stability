import JDRecovery
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JD

variable {P Y : Type*} [MeasurableSpace P] [MeasurableSpace Y]
  {σ : Measure P} {τ : Measure Y} [IsFiniteMeasure σ] [IsProbabilityMeasure τ]

namespace Product

variable (σ) (X : Y → ℝ) (hX : Integrable X τ)

def liftFun (b : Lp ℝ 1 σ) : Lp ℝ 1 (σ.prod τ) :=
  ((L1.integrable_coeFn b).mul_prod hX).toL1 _

omit [IsFiniteMeasure σ] [IsProbabilityMeasure τ] in
theorem lift_ae (b : Lp ℝ 1 σ) :
    ⇑(liftFun σ X hX b) =ᵐ[σ.prod τ] fun t => b t.1 * X t.2 :=
  ((L1.integrable_coeFn b).mul_prod hX).coeFn_toL1

def liftLinear : Lp ℝ 1 σ →ₗ[ℝ] Lp ℝ 1 (σ.prod τ) where
  toFun := liftFun σ X hX
  map_add' b c := by
    apply Lp.ext
    refine (lift_ae _ _ _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [lift_ae σ X hX b,lift_ae σ X hX c,
      Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add b c)] with x h₁ h₂ h₃
    simp only [Pi.add_apply,h₁,h₂,h₃,add_mul]
  map_smul' c b := by
    apply Lp.ext
    refine (lift_ae _ _ _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    filter_upwards [lift_ae σ X hX b,
      Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c b)] with x h₁ h₂
    simp only [Pi.smul_apply,h₁,h₂,smul_eq_mul,mul_assoc,RingHom.id_apply]

theorem lift_norm (b : Lp ℝ 1 σ) :
    ‖liftLinear σ X hX b‖ = (∫ y, ‖X y‖ ∂τ)*‖b‖ := by
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,mul_comm,
    ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [lift_ae σ X hX b] with z hz
  change ‖liftFun σ X hX b z‖ = _
  rw [hz,norm_mul]

def lift : Lp ℝ 1 σ →L[ℝ] Lp ℝ 1 (σ.prod τ) :=
  (liftLinear σ X hX).mkContinuous _ (fun b => (lift_norm σ X hX b).le)

variable {σ}

def G (l : Test (P × Y)) (τ : Measure Y) (X : Y → ℝ) (x : P) :=
  ∫ y, l.f (x,y)*X y ∂τ

omit [IsFiniteMeasure σ] [IsProbabilityMeasure τ] in
include hX in
theorem mul_int (l : Test (P × Y)) (b : Lp ℝ 1 σ) :
    Integrable (fun t => l.f t * (b t.1 * X t.2)) (σ.prod τ) :=
  ((L1.integrable_coeFn b).mul_prod hX).bdd_mul l.meas.aestronglyMeasurable
    ⟨1,fun x => by simpa using l.bd x⟩

omit [IsFiniteMeasure σ] [IsProbabilityMeasure τ] in
theorem section_eq (l : Test (P × Y)) (b : Lp ℝ 1 σ) (x : P) :
    (∫ y, l.f (x,y) * (b x * X y) ∂τ) = G l τ X x*b x := by
  rw [G, ← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

omit [IsFiniteMeasure σ] in
include hX in
theorem G_int (l : Test (P × Y)) (b : Lp ℝ 1 σ) :
    Integrable (fun x => G l τ X x * b x) σ :=
  (mul_int X hX l b).integral_prod_left.congr
    (Eventually.of_forall (section_eq X l b))

theorem lift_pair (l : Test (P × Y)) (b : Lp ℝ 1 σ) :
    l.eval (σ.prod τ) (lift σ X hX b) = ∫ x, G l τ X x*b x ∂σ := by
  rw [Test.eval_eq]
  refine (integral_congr_ae (EventuallyEq.rfl.mul (lift_ae σ X hX b))).trans ?_
  rw [integral_prod _ (mul_int X hX l b)]
  exact integral_congr_ae (Eventually.of_forall (section_eq X l b))

def base (σ : Measure P) (τ : Measure Y) [IsFiniteMeasure σ] [IsProbabilityMeasure τ] :
    Lp ℝ 1 σ →L[ℝ] Lp ℝ 1 (σ.prod τ) :=
  lift σ _ (integrable_const (1:ℝ))

def alpha (l : Test (P × Y)) (τ : Measure Y) (x : P) := ∫ y, l.f (x,y) ∂τ

theorem base_pair (l : Test (P × Y)) (b : Lp ℝ 1 σ) :
    l.eval (σ.prod τ) (base σ τ b) = ∫ x, alpha l τ x*b x ∂σ := by
  simpa only [base,G,alpha,mul_one] using lift_pair _ (integrable_const (1:ℝ)) l b (τ:=τ)

theorem base_ae (b : Lp ℝ 1 σ) :
    ⇑(base σ τ b) =ᵐ[σ.prod τ] fun t => b t.1 := by
  simpa only [mul_one] using lift_ae σ _ (integrable_const (1:ℝ)) b (τ:=τ)

end Product
end Planar.JD

