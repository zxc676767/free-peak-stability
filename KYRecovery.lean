import KYBody
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.KY
open Planar.JD Planar.JD.Product

variable {P Y : Type*} [MeasurableSpace P] [MeasurableSpace Y]
  {σ : Measure P} {τ : Measure Y} [IsFiniteMeasure σ] [IsProbabilityMeasure τ]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {A : Fields σ τ E} {p : ℕ → C(E,ℝ)} {δ : ℕ → ℝ}
  {K : Set (Lp ℝ 1 σ)} {C en : ℝ} {l : Test (P × Y)} {a : ℝ}


/-- Essential uniform convergence of the radii, including arbitrary
null sets of exceptional directions at each index. -/
def UniformAE (σ : Measure P) (r : ℕ → P → ℝ) (ρ : P → ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ᵐ y ∂σ, |r j y-ρ y| ≤ ε

structure Rays (A : Fields σ τ E) (p : ℕ → C(E,ℝ)) where
  ρ : P → ℝ
  r : ℕ → P → ℝ
  θ : P → ℝ
  m : ℝ
  pos : 0 < m
  lower : ∀ᵐ y ∂σ, m ≤ ρ y
  density : ∀ᵐ y ∂σ, A.D y = θ y*(ρ y)^2
  reference : ∀ᶠ j in atTop, ∀ᵐ y ∂σ, p j (A.ω y) = (r j y)⁻¹
  uniform : UniformAE σ r ρ

namespace Rays
variable {R : Rays A p}

/-- Radial recovery data. The trial bodies are recentered so the
origin is the interior reference point, and A.e = -p₀. -/
def Realizes (R : Rays A p) (δ : ℕ → ℝ) (b : Lp ℝ 1 σ) :=
  ∃ (G : ℕ → Set E) (s : ℕ → P → ℝ) (g : ℕ → Lp ℝ 1 σ),
    (∀ᶠ j in atTop, Convex ℝ (G j) ∧ 0 ∈ interior (G j) ∧ A.e ∈ G j ∧
      ∀ᵐ y ∂σ, 0 < s j y ∧ s j y • A.ω y ∈ G j ∧
        s j y • A.ω y ∉ interior (G j) ∧
        g j y = R.θ y * (s j y-R.r j y)/δ j) ∧
    UniformAE σ s R.ρ ∧ Tendsto g atTop (𝓝 (b - A.v⁻¹ • A.U))

omit [IsFiniteMeasure σ] [IsProbabilityMeasure τ] in
theorem weight_limit (R : Rays A p) {q : C(E,ℝ)}
    (hq : ∀ᵐ y ∂σ, q (A.ω y) = (R.ρ y)⁻¹) :
    Tendsto (fun j => A.weight (p j)) atTop (𝓝 (A.weight q)) := by
  refine small_relative (v:=fun _ => A.weight q) (w:=fun _ => A.D)
    (B:=‖A.D‖+1) (by positivity)
    (Eventually.of_forall fun _ => (lt_add_one _).le) tendsto_const_nhds ?_
  intro ε he
  let η := min (ε*R.m/2) (1/2)
  have hm := R.pos
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [R.reference,R.uniform _ (mul_pos hη hm)] with j hj hj'
  have hp : ⇑(A.weight (p j)) =ᵐ[σ] _ := (A.weight_int (p j)).coeFn_toL1
  have hq' : ⇑(A.weight q) =ᵐ[σ] _ := (A.weight_int q).coeFn_toL1
  filter_upwards [hj,hj',hp,hq,hq',R.lower] with y hy hy' hy₁ hy₂ hy₃ hy₄
  have hle : |(R.r j y)⁻¹-(R.ρ y)⁻¹| ≤ ε := by
    refine (reciprocal_modulus hm hy₄ hη (min_le_right _ _) hy').trans ?_
    rw [div_le_iff₀ hm]
    linarith only [show η ≤ ε*R.m/2 from min_le_left _ _]
  rw [hy₁,hy₃,hy,hy₂,← mul_sub,abs_mul,mul_comm ε]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

theorem lift_limit (R : Rays A p) {q : C(E,ℝ)}
    (hq : ∀ᵐ y ∂σ, q (A.ω y) = (R.ρ y)⁻¹) :
    Tendsto (fun j => A.data.Q (p j)) atTop (𝓝 (A.data.Q q)) :=
  (A.B.continuous.tendsto _).comp (R.weight_limit hq)

omit [IsFiniteMeasure σ] [IsProbabilityMeasure τ] in
theorem correction (R : Rays A p) {s : ℕ → P → ℝ}
    (hs : UniformAE σ s R.ρ) {F : ℕ → C(E,ℝ)} {g : ℕ → Lp ℝ 1 σ}
    (hf : ∀ᶠ j in atTop, ∀ᵐ y ∂σ,
      F j (A.ω y) = (s j y)⁻¹ ∧ g j y = R.θ y * (s j y-R.r j y)/δ j)
    {b : Lp ℝ 1 σ} (hg : Tendsto g atTop (𝓝 (b-A.v⁻¹ • A.U))) :
    Tendsto (fun j => A.field (p j) (δ j) (F j)) atTop (𝓝 b) := by
  let u := A.v⁻¹ • A.U
  have ht := (tendsto_const_nhds (x:=u)).add hg
  change Tendsto (fun j => u+g j) atTop (𝓝 (u+(b-u))) at ht
  rw [add_sub_cancel] at ht
  refine small_relative (w:=g) (B:=‖b-u‖+1) (by positivity)
    (hg.norm.eventually_le_const (lt_add_one _)) ht ?_
  intro ε he
  let η := min (ε/10) (1/2)
  have hm := R.pos
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hf,R.reference,R.uniform _ (mul_pos hη hm),hs _ (mul_pos hη hm)]
    with j hj hj' hr hu
  filter_upwards [hj,hj',hr,hu,R.lower,R.density,A.field_ae (p j) (δ j) (F j),
    Lp.coeFn_add u (g j),Lp.coeFn_smul A.v⁻¹ A.U] with y h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  obtain ⟨hr',hs',h⟩ := ratio_modulus (hm.trans_le h₅) hη (min_le_right _ _)
    (h₃.trans (mul_le_mul_of_nonneg_left h₅ hη.le)) (h₄.trans (mul_le_mul_of_nonneg_left h₅ hη.le))
  have eq : A.field (p j) (δ j) (F j) y - (u + g j) y =
      ((R.ρ y)^2/(R.r j y*s j y)-1)*g j y := by
    rw [h₇,h₈,Pi.add_apply,show u y=A.U y/A.v by
      unfold u; rw [h₉,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul],h₆,h₂,h₁.1,h₁.2]
    rw [show (R.r j y)⁻¹-(s j y)⁻¹=(s j y-R.r j y)/(R.r j y*s j y) by field_simp]
    ring
  rw [eq,abs_mul]
  exact mul_le_mul_of_nonneg_right (h.trans (by
    linarith only [show η ≤ ε/10 from min_le_left _ _])) (abs_nonneg _)

end Rays
end Planar.KY

