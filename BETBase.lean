import BDNResult
import BBCSpill
import ORWeighted

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BET
open Dimension ND NP NJ OP
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p : Space (m+2)}
  {F : Dir (m+2) → ℝ} {G : ℕ → Dir (m+2) → ℝ}
  {E k : ℝ} {S A B : ℕ → Set (Space (m+2))}

def excess (k x : ℝ) := max (|x|-k) 0

def avg (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) :=
  OR.average K F / ((m+2:ℕ):ℝ)

def tail (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (k : ℝ) :=
  avg K (fun ω => excess k (F ω))

theorem excess_le (hk : 0≤k) (x : ℝ) : |excess k x| ≤ |x| := by
  rw [excess,abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ hk) (abs_nonneg _)

theorem excess_diff (k x y : ℝ) : |excess k x-excess k y| ≤ |x-y| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le x y

theorem trace_mem (h : BDN.Marked K p 2 F E S A B) (j : ℕ) :
    MemLp (BBC.trace (S j) (A j) (B j)) 2 (σ (m+2)) :=
  BBC.square (h.stage j).body (h.coupled.center j) (h.stage j).left (h.stage j).right

theorem trace_l1 (hf : MemLp F 2 (σ (m+2))) (h : BDN.Marked K p 2 F E S A B) :
    Tendsto (fun j => ∫ ω, |BBC.trace (S j) (A j) (B j) ω-F ω| ∂σ (m+2))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun j => ∫ ω, |BBC.trace (S j) (A j) (B j) ω-F ω|^2 ∂σ (m+2))
      atTop (𝓝 0) := by
    simpa only [OQ.error,OQ.loss,BBC.trace,div_one] using h.trace
  have hs := (ht.const_mul ((σ (m+2)).real univ)).sqrt
  rw [mul_zero,Real.sqrt_zero] at hs
  refine squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _)))
    (Eventually.of_forall fun j => ?_) hs
  have hd := (trace_mem h j).sub hf
  have hi := (hd.integrable (by norm_num)).abs
  have hq := (memLp_two_iff_integrable_sq_norm hd.1).mp hd
  by_cases hu : (σ (m+2)).real univ=0
  · have he : σ (m+2) = 0 := Measure.measure_univ_eq_zero.mp
      ((ENNReal.toReal_eq_zero_iff _).mp hu |>.resolve_right (measure_ne_top _ _))
    simp [he]
  have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm hu)
  have hh := NJ.jensen hp hi (by simpa only [Real.norm_eq_abs,abs_abs] using hq)
  rw [Real.norm_eq_abs,sq_abs] at hh
  refine Real.le_sqrt_of_sq_le ?_
  simpa only [Real.norm_eq_abs,abs_abs,Pi.sub_apply] using hh

theorem avg_int (hk : PR.Solid K) (hi : 0∈interior K) (hf : MemLp F 2 (σ (m+2))) :
    Integrable (fun ω => power K ω*F ω) (σ (m+2)) := by
  obtain ⟨_,_,hm⟩ := OR.bound_power hk (fun _ => hk) (OQ.constant_near K)
    (Eventually.of_forall fun _ => hi)
  obtain ⟨_,h⟩ := hm.exists
  exact OR.power_times hk hi hf h

end Planar.BET
