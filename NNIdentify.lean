import NNRidge

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

open Polynomial
variable [Fintype ι] {A : ι → Space (n+2) →L[ℝ] ℝ}
  {q : Space (n+2)} {Q : Polynomial ℝ}

def mean (F : ∀ i, Frame (A i)) (h d : ι → ℝ) :=
  linear F h d/(((n+2:ℕ):ℝ)*volume.real (cell A h))

def mixed (F : ∀ i, Frame (A i)) (h d : ι → ℝ) :=
  quadratic F h d/(((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)*volume.real (cell A h))

def energy (F : ∀ i, Frame (A i)) (h d : ι → ℝ) := (mean F h d)^2-mixed F h d

theorem identify (hk : PR.Solid (cell A h)) (hp : ∀ i, A i q<h i)
    (hi : ∀ i, Facet A h i) (F : ∀ i, Frame (A i)) {x y : ℝ} (ha : 0<a)
    (hv : ∀ t>0, t*a<1 → volume.real (cell A (h+t • d))=volume.real (cell A h)*
        (1+((n+2:ℕ):ℝ)*x*t+((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)/2*y*t^2+t^3*Q.eval t)) :
    mean F h d=x ∧ mixed F h d=y := by
  let V := volume.real (cell A h)
  let b := ((n+2:ℕ):ℝ)*x
  let c := ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)/2*y
  let P := C V*(1+C b*X+C c*X^2+X^3*Q)
  have hP : Local (fun t => volume.real (cell A (h+t • d))) P := by
    constructor
    · simp [P,V]
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (one_div_pos.mpr ha))] with t ht hu
    rw [hv _ ht ((lt_div_iff₀ ha).mp hu)]
    simp only [P,V,b,c,eval_C,eval_mul,eval_add,eval_one,eval_X,eval_pow]
  obtain ⟨h₁,h₂⟩ := ridge_formula hk.compact hp hi F hP
  have he₁ : P.coeff 1=V*b := by
    unfold P
    rw [coeff_C_mul,coeff_add,coeff_add,coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,
      coeff_X_pow_mul']
    norm_num [Polynomial.coeff_one]
  have he₂ : P.coeff 2=V*c := by
    unfold P
    rw [coeff_C_mul,coeff_add,coeff_add,coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,
      coeff_X_pow_mul']
    norm_num [Polynomial.coeff_one]
  have hh := hk.pos
  rw [mean,mixed,←h₁,←h₂,he₁,he₂]
  unfold V b c
  constructor <;> field_simp <;> ring

end Planar.NN
