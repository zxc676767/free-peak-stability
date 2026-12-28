import NNZero
import HPRidge

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

variable [Fintype ι] {A : ι → Space (n+2) →L[ℝ] ℝ} {q : Space (n+2)}
    (F : ∀ i, Frame (A i))

def meanMap (h : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := mean F h
  map_add' d w := by simp only [mean,linear,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_div]
  map_smul' a d := by
    simp only [mean,linear,Pi.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum,mul_div_assoc,
      RingHom.id_apply]

def bend (h : ι → ℝ) (i : ι) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun d := ∑ j : {j // j≠i}, (d j-d i*(F i).coef j)*(F i).ridge h j
  map_add' d w := by
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    ring
  map_smul' a d := by
    rw [RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

def raw (h : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun d w : ι → ℝ =>
    (∑ i, d i * (bend F h i w))/(((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)*volume.real (cell A h))) ?_ ?_ ?_ ?_
  · intros; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,add_div]
  · intros; simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum,mul_div_assoc]
  · intros; simp only [map_add,mul_add,Finset.sum_add_distrib,add_div]
  intro a d w
  simp only [map_smul,smul_eq_mul,←mul_div_assoc,Finset.mul_sum]
  refine congrArg (·/_) (Finset.sum_congr rfl fun i _ => ?_)
  ring

def pair (h : ι → ℝ) := (1/2:ℝ) • (raw F h+(raw F h).flip)

theorem pair_eq (h d w : ι → ℝ) :
    pair F h d w = (1/2:ℝ)*(raw F h d w+raw F h w d) := by
  simp only [pair,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,LinearMap.flip_apply]

theorem pair_symm (h d w : ι → ℝ) : pair F h d w=pair F h w d := by
  rw [pair_eq,pair_eq,add_comm]

theorem pair_diag (h d : ι → ℝ) : pair F h d d=mixed F h d := by
  rw [pair_eq]
  change (1/2:ℝ)*(mixed F h d+mixed F h d)=_
  ring

def form (hk : PR.Solid (cell A h)) (hp : ∀ i, A i q<h i)
    (hi : ∀ i, Facet A h i) (hh : ∀ i, 0≤h i) : HP.Form (ι → ℝ) where
  B := pair F h
  symm := pair_symm F h
  time := meanMap F h
  slice d hd := by
    change mean F h d=0 at hd
    have ha := (density hk hp hi hh F d).1
    rw [energy,hd] at ha
    rw [pair_diag]
    linarith

end Planar.NN
