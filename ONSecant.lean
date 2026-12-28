import ONCompact
import ONFinite

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

variable {m : ℕ} {U V : ℕ → Set (Space (m+2))} {δ : ℕ → ℝ}

variable {E : ℝ}

theorem exact_lower (m : ℕ) {P : Polynomial ℝ}
    (hc : ∀ t∈Ioo (0:ℝ) 1,
      E≤ -P.derivative.derivative.eval t/(((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)))
    (hu : 0≤u) (hv : v≤1) (ht : t∈Ioo u v) :
    ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*(t-u)*(v-t)*E ≤ P.eval t-chord (fun x => P.eval x) u v t := by
  obtain ⟨r,hr,he⟩ := rolle (f:=fun t => P.eval t) (f₁:=fun t => P.derivative.eval t)
    (f₂:=fun t => P.derivative.derivative.eval t) ht (fun x _ => P.hasDerivAt x)
      (fun x _ => P.derivative.hasDerivAt x)
  have hh := (le_div_iff₀ (by positivity : 0<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ))).mp
    (hc r ⟨hu.trans_lt hr.1,hr.2.trans_le hv⟩)
  have h₁ := mul_le_mul_of_nonneg_left hh (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)).le
  linarith only [he,h₁]

def excess (U V : Set (Space (m+2))) (δ t : ℝ) :=
  (volume.real (segment U V t)-1)/δ^2

theorem excess_limit {G : ∀ j, Data (U j) (V j)} {P : Polynomial ℝ}
    (hP : Jet (fun j => rescale (δ j) (G j).P) P) (ht : t∈Icc (0:ℝ) 1) :
    Tendsto (fun j => excess (U j) (V j) (δ j) t) atTop (𝓝 (P.eval t)) := by
  refine (hP (fun _ => t) t tendsto_const_nhds).1.congr fun j => ?_
  rw [rescale_eval,(G j).path _ ht,excess]

theorem chord_limit {G : ∀ j, Data (U j) (V j)} {P : Polynomial ℝ}
    (hP : Jet (fun j => rescale (δ j) (G j).P) P)
    (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) (t : ℝ) :
    Tendsto (fun j => chord (excess (U j) (V j) (δ j)) u v t) atTop
      (𝓝 (chord (fun x => P.eval x) u v t)) := by
  exact (((excess_limit (G:=G) hP hu).const_mul (v-t)).add
    ((excess_limit (G:=G) hP hv).const_mul (t-u))).div_const _

end Planar.ON
