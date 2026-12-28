import NIFamily
import NITaylor

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

open ND
variable {m : ℕ}

theorem offsets (z : Space n) (he : ∀ i, w i=d i+a*h i+L i z) (t : ℝ) :
    h+t • d=off L ((1-t*a) • h+t • w) (t • z) := by
  ext i
  simp only [off,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he]
  ring

namespace Motion
variable {D : Motion (m+2) ι} {P : Polynomial ℝ} {z : Space (m+2)}

/-- Undo the translation and dilation. The original signed variation
has exact normalized coefficients on the full interval 0 < t < 1/a. -/
theorem Spectrum.direct (hP : D.Spectrum P)
    (he : ∀ i, D.w i=d i+a*D.h i+D.L i z) :
    ∃ Q : Polynomial ℝ, ∀ t>0, t*a<1 →
      volume.real (cell D.L (D.h+t • d))=D.V₀*
      (1+((m+2:ℕ):ℝ)*(D.X P-a)*t+
      ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*(D.Z P-2*a*D.X P+a^2)*t^2+t^3*Q.eval t) := by
  obtain ⟨Q,hQ⟩ := undo m a (D.X P) (D.Z P) (D.R P)
  refine ⟨Q,?_⟩
  intro t ht hu
  rw [offsets z he,off_cell,PR.vol_translate,← hQ]
  exact hP.volume_eq ht (sub_pos.mpr hu)

theorem Spectrum.nonnegative (hP : D.Spectrum P) :
    0≤(D.X P)^2-D.Z P := by
  have hs : 0<1+((m+2:ℕ):ℝ)*(0:ℝ) := by simp
  refine ge_of_tendsto (hP.variance hs) ?_
  filter_upwards [hP.laws hs] with t ht
  exact div_nonneg (sub_nonneg.mpr (ht.1.var_sharp (by omega) hs).1) (sq_nonneg _)

end Motion

end Planar.NI
