import NNPerturb
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

open Polynomial

def Local (f : ℝ → ℝ) (P : Polynomial ℝ) : Prop :=
  P.eval 0=f 0 ∧ (∀ᶠ t in 𝓝[>] (0:ℝ), P.eval t=f t)

variable {f : ℝ → ℝ} {P : Polynomial ℝ}

theorem Local.limit (h : Local f P) :
    Tendsto (fun t => (f t-f 0)/t) (𝓝[>] (0:ℝ)) (𝓝 (P.coeff 1)) := by
  have hu := ((P.hasDerivAt 0).tendsto_slope_zero).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsWithin_mono _ fun t ht => (show 0<t from ht).ne')
  rw [←coeff_zero_eq_eval_zero P.derivative,coeff_derivative] at hu
  simp only [Nat.cast_zero,zero_add,mul_one,smul_eq_mul,inv_mul_eq_div] at hu
  refine hu.congr' ?_
  filter_upwards [h.2] with t ht
  rw [ht,h.1]

theorem Local.derivative (h : Local f P) :
    HasDerivWithinAt f (P.coeff 1) (Ioi 0) 0 := by
  have hp := (P.hasDerivAt 0).hasDerivWithinAt (s:=Ioi 0)
  rw [←coeff_zero_eq_eval_zero P.derivative,coeff_derivative] at hp
  simp only [Nat.cast_zero,zero_add,mul_one] at hp
  exact hp.congr_of_eventuallyEq (EventuallyEq.symm h.2) h.1.symm

theorem original [Finite ι] (hk : IsCompact (cell L h)) (hp : ∀ i, L i p<h i)
    (d : ι → ℝ) :
    ∃ Q : Polynomial ℝ, Local (fun t => volume.real (cell L (h+t • d))) Q := by
  let b := off L h p
  have hb : IsCompact (cell L b) := by
    unfold b
    rw [off_cell]; exact hk.image (continuous_const.add continuous_id)
  have hb' : ∀ i, 0<b i := fun i => sub_pos.mpr (hp i)
  have h₀ : ∀ i, L i 0<b i := fun i => by rw [map_zero];exact hb' i
  obtain ⟨w,a,z,ha,he,hw,_,hf⟩ := realize hb h₀ (fun i => (hb' i).le) d
  obtain ⟨P,hd,hP,hu⟩ := hf.expansion hb h₀ (fun i => (hw i).le)
  let Q : Polynomial ℝ := ∑ i∈Finset.range (n+1), C (P.coeff i)*X^i*(1-X*C a)^(n-i)
  have hh (t : ℝ) : volume.real (cell L (h+t • d))=volume.real (cell L (b+t • d)) := by
    have hx : b+t • d=off L (h+t • d) p := by
      ext i
      simp only [b,off,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hx,off_cell,PR.vol_translate]
  have hq (t : ℝ) (ht : 0<1-t*a) :
      Q.eval t=(1-t*a)^n*P.eval (t/(1-t*a)) := by
    rw [reverse_sum hd ht]
    simp only [Q,eval_finset_sum,eval_mul,eval_pow,eval_C,eval_X,eval_sub,eval_one]
  refine ⟨Q,?_,?_⟩
  · dsimp only
    rw [hh,hq 0 (by simp)]
    simpa only [zero_mul,sub_zero,one_pow,zero_div,one_mul,zero_smul,add_zero,←coeff_zero_eq_eval_zero] using hP
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (one_div_pos.mpr ha))] with t ht hu'
  have ht' := sub_pos.mpr ((lt_div_iff₀ ha).mp hu')
  rw [hh,offsets z he,off_cell,PR.vol_translate,scaled _ _ _ ht',smul_volume _ ht'.le,hq _ ht',
    hu _ (div_pos ht ht')]

end Planar.NN
