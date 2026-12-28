import JDTensor
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JD

variable {P Y : Type*} [MeasurableSpace P] [MeasurableSpace Y]
  {σ : Measure P} {τ : Measure Y} [IsFiniteMeasure σ] [IsProbabilityMeasure τ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Product

/-- Boundary data. The normal covector ν(p) acts on the translation
space E. The compact range of ω can be the closed unit sphere. -/
structure Fields (σ : Measure P) (τ : Measure Y) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  e : E
  ne : e ≠ 0
  n : ℝ
  hn : 0 < n
  r : ℝ
  hr : 0 < r
  v : ℝ
  hv : 0 < v
  X : Y → ℝ
  hX : Integrable X τ
  U : Lp ℝ 1 σ
  h : Lp ℝ 1 σ
  D : Lp ℝ 1 σ
  ω : P → E
  hω : ∀ f : C(E,ℝ), Measurable (fun x => f (ω x))
  compact : ∃ K : Set E, IsCompact K ∧ ∀ x, ω x ∈ K
  ν : P → (E →L[ℝ] ℝ)
  hν : ∀ z, Integrable (fun x => ν x z) σ

namespace Fields
variable (A : Fields σ τ E)


omit [IsFiniteMeasure σ] [IsProbabilityMeasure τ] in
theorem weight_int (f : C(E,ℝ)) : Integrable (fun x => A.D x * f (A.ω x)) σ := by
  obtain ⟨K,hK,hm⟩ := A.compact
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn f.continuous.continuousOn
  simpa only [mul_comm] using (L1.integrable_coeFn A.D).bdd_mul
    (A.hω f).aestronglyMeasurable ⟨C,fun x => hC _ (hm x)⟩

def weight : C(E,ℝ) →ₗ[ℝ] Lp ℝ 1 σ where
  toFun f := (A.weight_int f).toL1 _
  map_add' f g := by
    apply Lp.ext
    refine (A.weight_int _).coeFn_toL1.trans
      (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [(A.weight_int f).coeFn_toL1,(A.weight_int g).coeFn_toL1] with x hx hy
    simp only [Pi.add_apply,hx,hy,ContinuousMap.add_apply,mul_add]
  map_smul' c f := by
    apply Lp.ext
    refine (A.weight_int _).coeFn_toL1.trans
      (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    filter_upwards [(A.weight_int f).coeFn_toL1] with x hx
    simp only [Pi.smul_apply,hx,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def translation : E →ₗ[ℝ] Lp ℝ 1 σ where
  toFun z := (A.hν z).toL1 _
  map_add' z w := by
    apply Lp.ext
    refine (A.hν _).coeFn_toL1.trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [(A.hν z).coeFn_toL1,(A.hν w).coeFn_toL1] with x hx hy
    simp only [Pi.add_apply,hx,hy,map_add]
  map_smul' c z := by
    apply Lp.ext
    refine (A.hν _).coeFn_toL1.trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    filter_upwards [(A.hν z).coeFn_toL1] with x hx
    simp only [Pi.smul_apply,hx,map_smul,smul_eq_mul,RingHom.id_apply]

def B : Lp ℝ 1 σ →L[ℝ] Lp ℝ 1 (σ.prod τ) :=
  lift σ A.X A.hX - (A.n*A.r)⁻¹ •
    (L1.integralCLM (μ:=σ) (E:=ℝ)).smulRight (base σ τ A.h)

def η (b : Lp ℝ 1 σ) := - (∫ x, b x ∂σ)/(A.n*A.r)

theorem B_eq (b : Lp ℝ 1 σ) :
    A.B b = lift σ A.X A.hX b + A.η b • base σ τ A.h := by
  change lift σ A.X A.hX b - (A.n*A.r)⁻¹ • (L1.integralCLM b • base σ τ A.h) = _
  rw [← L1.integral_eq,L1.integral_eq_integral,smul_smul,η,sub_eq_add_neg,← neg_smul]
  congr 2
  ring

def data : Data (σ.prod τ) E where
  e := A.e
  ne := A.ne
  r := A.r
  pos := A.hr
  U := base σ τ A.U
  S := (base σ τ).toLinearMap.comp A.translation
  W := A.B (A.v⁻¹ • A.U)
  Q := A.B.toLinearMap.comp A.weight

def field (p : C(E,ℝ)) (δ : ℝ) (f : C(E,ℝ)) :=
  A.v⁻¹ • A.U + δ⁻¹ • (A.weight p - A.weight f)

def candidate (z : E) (b : Lp ℝ 1 σ) := base σ τ (A.translation z) + A.B b

theorem shift (p : C(E,ℝ)) (δ : ℝ) (z : E) (f : C(E,ℝ)) :
    A.data.shift p δ z f = A.candidate z (A.field p δ f) := by
  change base σ τ (A.translation z) + A.B (A.v⁻¹ • A.U) +
    δ⁻¹ • (A.B (A.weight p)-A.B (A.weight f)) = _
  rw [candidate,field,map_add,map_smul A.B _ (A.weight p-A.weight f),map_sub,add_assoc]

omit [IsFiniteMeasure σ] [IsProbabilityMeasure τ] in
theorem field_ae (p : C(E,ℝ)) (δ : ℝ) (f : C(E,ℝ)) :
    ⇑(A.field p δ f) =ᵐ[σ] fun x =>
      A.U x/A.v + A.D x*(p (A.ω x)-f (A.ω x))/δ := by
  unfold field
  filter_upwards [Lp.coeFn_add (A.v⁻¹ • A.U) (δ⁻¹ • (A.weight p-A.weight f)),
    Lp.coeFn_smul A.v⁻¹ A.U,Lp.coeFn_smul δ⁻¹ (A.weight p-A.weight f),
    Lp.coeFn_sub (A.weight p) (A.weight f),
    show ⇑(A.weight p) =ᵐ[σ] _ from (A.weight_int p).coeFn_toL1,
    show ⇑(A.weight f) =ᵐ[σ] _ from (A.weight_int f).coeFn_toL1] with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,smul_eq_mul,h₄,Pi.sub_apply,h₅,h₆]
  ring

end Fields
end Product
end Planar.JD

