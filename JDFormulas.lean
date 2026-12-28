import JDFields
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

def c : ℝ := (∫ x, alpha l τ x * A.h x ∂σ)/A.n

def g (x : P) := A.r * G l τ A.X x

theorem B_pair (b : Lp ℝ 1 σ) :
    A.r*l.eval (σ.prod τ) (A.B b) = ∫ x, (A.g l x-A.c l)*b x ∂σ := by
  have hi := (G_int A.X A.hX l b).const_mul A.r
  have hj := (L1.integrable_coeFn b).const_mul (A.c l)
  rw [A.B_eq,map_add,map_smul,smul_eq_mul,lift_pair,base_pair]
  simp_rw [g,sub_mul,mul_assoc]
  rw [integral_sub hi hj,integral_const_mul,integral_const_mul]
  unfold η c
  have h₁ := A.hr
  have h₂ := A.hn
  field_simp
  ring

theorem pair_eq (f : C(E,ℝ)) :
    A.data.pairing l f = ∫ x, (A.g l x-A.c l)*(A.D x*f (A.ω x)) ∂σ := by
  refine (A.B_pair l (A.weight f)).trans ?_
  exact integral_congr_ae (EventuallyEq.rfl.mul (A.weight_int f).coeFn_toL1)

theorem trans_eq (z : E) :
    l.eval (σ.prod τ) (A.data.S z) = ∫ x, alpha l τ x * A.ν x z ∂σ := by
  refine (base_pair l (A.translation z)).trans ?_
  exact integral_congr_ae (EventuallyEq.rfl.mul (A.hν z).coeFn_toL1)

theorem trace_eq :
    l.eval (σ.prod τ) A.data.U = ∫ x, alpha l τ x * A.U x ∂σ :=
  base_pair l A.U

def valid (a : ℝ) :=
  (∀ z, (∫ x, alpha l τ x * A.ν x z ∂σ) = 0) ∧ 0 ≤ a ∧
  ∀ f, Support f → 0 ≤ (∫ x, (A.g l x-A.c l)*(A.D x*f (A.ω x)) ∂σ)+a*f A.e

theorem valid_iff (a : ℝ) : A.data.Valid l a ↔ A.valid l a := by
  simp only [Data.Valid,Polar,valid,trans_eq,pair_eq]
  rfl

def ψ (a : ℝ) (p : C(E,ℝ)) (δ : ℝ) :=
  (∫ x, (A.g l x-A.c l)*(A.U x/A.v) ∂σ)+
    ((∫ x, (A.g l x-A.c l)*(A.D x*p (A.ω x)) ∂σ)+a)/δ

theorem slack_eq (a : ℝ) (p : C(E,ℝ)) (δ : ℝ) :
    A.data.slack p δ l a = A.ψ l a p δ := by
  rw [Data.slack,A.pair_eq,ψ]
  congr 1
  refine (A.B_pair l (A.v⁻¹ • A.U)).trans ?_
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul A.v⁻¹ A.U] with x hx
  simp only [hx,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]


def J (z : E) (b : Lp ℝ 1 σ) :=
  ∫ x, ∫ y, |A.U x-A.η b*A.h x-A.ν x z-A.X y*b x| ∂τ ∂σ

theorem cost_eq (z : E) (b : Lp ℝ 1 σ) :
    ‖A.data.U - A.candidate z b‖ = A.J z b := by
  let R : P × Y → ℝ := fun t =>
    |A.U t.1-A.η b*A.h t.1-A.ν t.1 z-A.X t.2*b t.1|
  have he : (fun t => ‖(A.data.U - A.candidate z b) t‖) =ᵐ[σ.prod τ] R := by
    change (fun t => ‖(base σ τ A.U - A.candidate z b) t‖) =ᵐ[σ.prod τ] R
    let Z := base σ τ (A.translation z)
    let X := lift σ A.X A.hX b
    let H := base σ τ A.h
    have hT : ⇑(A.translation z) =ᵐ[σ] (fun x => A.ν x z) := (A.hν z).coeFn_toL1
    have hX : ⇑X =ᵐ[σ.prod τ] _ := lift_ae σ A.X A.hX b
    rw [candidate,A.B_eq]
    filter_upwards [Lp.coeFn_sub (base σ τ A.U) (Z + (X+A.η b • H)),
      base_ae A.U, Lp.coeFn_add Z (X+A.η b • H), base_ae (A.translation z),
      Lp.coeFn_add X (A.η b • H), hX, Lp.coeFn_smul (A.η b) H,base_ae A.h,
      Measure.quasiMeasurePreserving_fst.ae hT] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    change ‖(base σ τ A.U - (Z + (X+A.η b • H))) t‖ = _
    dsimp [Z,X,H] at *
    simp only [h₁,Pi.sub_apply,h₂,h₃,Pi.add_apply,h₄,h₅,h₆,h₇,Pi.smul_apply,
      smul_eq_mul,h₈,h₉,Real.norm_eq_abs,R]
    congr 1
    ring
  rw [L1.norm_eq_integral_norm,integral_congr_ae he]
  exact integral_prod R ((L1.integrable_coeFn _).norm.congr he)

def primal (p : C(E,ℝ)) (δ : ℝ) : Set ℝ :=
  {x | ∃ z f, Feasible A.e f ∧ A.J z (A.field p δ f) = x}

theorem primal_eq (p : C(E,ℝ)) (δ : ℝ) :
    A.data.costs p δ = A.primal p δ := by
  ext x
  constructor
  · rintro ⟨_,⟨z,f,hf,rfl⟩,rfl⟩
    exact ⟨z,f,hf,by rw [A.shift,A.cost_eq]⟩
  · rintro ⟨z,f,hf,rfl⟩
    exact ⟨_,⟨z,f,hf,rfl⟩,by rw [A.shift,A.cost_eq]⟩
end Fields
end Product
end Planar.JD

