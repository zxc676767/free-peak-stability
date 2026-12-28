import ODVolume
import ODFirst
import ODAmount
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

open JS LU JGTV ND Ref LK LP NA
variable {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}

variable {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}


def clockShift (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (a : ℝ) j :=
  clockAt s u v (F j) + a * rate s F j

def scalarCost (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (a : ℝ) (S : ℕ → Set (Space 2)) j :=
  amount s u v (F j) (clockShift s u v F a j)*volume.real (S j)

def ratioAt (X : ℕ → ℝ) j := Real.sqrt (1/X j)

def levelSlope (δ X : ℕ → ℝ) j := (ratioAt X j-1)/δ j

def levelBias (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (a : ℝ) (X : ℕ → ℝ) j :=
  ratioAt X j*((T (-s) (clockShift s u v F a j)-offsetF s u v (F j))/rate s F j)

theorem shift_limit (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) (hd : ∀ j, 0<rate s F j) (a : ℝ) :
    Tendsto (clockShift s u v F a) atTop (𝓝 0) ∧
    Tendsto (fun j => (T (-s) (clockShift s u v F a j)-offsetF s u v (F j))/rate s F j)
      atTop (𝓝 a) := by
  have hc := (offset_limit (by decide) hs h).comp hf
  have ht := ((error_limit 2 s).comp hf).sqrt
  rw [Real.sqrt_zero] at ht
  have h₀ : Tendsto (fun j => clockAt s u v (F j)) atTop (𝓝 0) := by
    have hu := (LB.time_cont (-s)).tendsto.comp hc
    simpa only [clockAt,show BP.time (-s) 0=0 by simp [BP.time],Function.comp_def] using hu
  constructor
  · simpa only [mul_zero,zero_add] using h₀.add (ht.const_mul a)
  have he := (h₀.const_mul (- -s)).rexp.mul (height_rate hd ht (-s) a)
  rw [mul_zero,Real.exp_zero,one_mul] at he
  have hx := hc.const_mul (-s)
  rw [mul_zero] at hx
  refine he.congr' ?_
  filter_upwards [hf.eventually (near_cross (by decide) hs h),
    hx.eventually_lt_const zero_lt_one] with i hi hv
  have heq : T (-s) (clockAt s u v (F i))=offsetF s u v (F i) :=
    (inverse_offset hi.2.1 hv).2
  simp only [Function.comp_apply,clockShift,T_add,heq,neg_neg]
  ring

theorem scalar_rate (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) (hd : ∀ j, 0<rate s F j) (a : ℝ)
    {S : ℕ → Set (Space 2)} {b : ℝ} (hv : First (rate s F) (fun j => volume.real (S j)) b) :
    First (rate s F) (scalarCost s u v F a S) ((1+2*s)*a+b) := by
  have ht := ((error_limit 2 s).comp hf).sqrt
  rw [Real.sqrt_zero] at ht
  have h₁ : First (rate s F) (fun j => amount s u v (F j) (clockAt s u v (F j))) 0 :=
    amount_limit hs h hf
  have h₂ := (h₁.mul (exp_rate hd ht ((1+2*s)*a)) hd ht).mul hv hd ht
  rw [zero_add] at h₂
  have he (j : ℕ) : scalarCost s u v F a S j =
      amount s u v (F j) (clockAt s u v (F j))*Real.exp ((1+2*s)*a*rate s F j)*volume.real (S j) := by
    rw [scalarCost,amount,amount,clockShift,mul_add,Real.exp_add,mul_assoc (1+2*s) a]
    ring
  simpa only [First,he] using h₂

end Planar.OD
