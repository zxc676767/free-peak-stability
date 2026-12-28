import ONData

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

variable {m : ℕ} {U V : Set (Space (m+2))} {δ : ℝ}

namespace Data
variable (G : Data U V)
include G

theorem unit_chord (hU : volume.real U=1) (hV : volume.real V=1) (t : ℝ) :
    chord (size U V) 0 1 t=1 := by
  have hu : segment U V 0=U := by
    rw [segment,sub_zero,one_smul,Set.zero_smul_set G.H.right.nonempty,add_zero]
  have hv : segment U V 1=V := by
    rw [segment,sub_self,one_smul,Set.zero_smul_set G.H.left.nonempty,zero_add]
  rw [chord,size,size,hu,hv,hU,hV,Real.one_rpow]
  ring

theorem unit_size (hU : volume.real U=1) (hV : volume.real V=1) (ht : t∈Ioo (0:ℝ) 1) :
    1≤size U V t :=
  (G.unit_chord hU hV t).symm.trans_le (G.H.gap le_rfl le_rfl ht)

/-- The second mixed energy at an interior summand is controlled by the
measured volume excess. The coefficient keeps both dimensional factors. -/
theorem select (hU : volume.real U=1) (hV : volume.real V=1)
    (hδ : 0<δ) (ht : t∈Ioo (0:ℝ) 1) :
    ∃ r∈Ioo (0:ℝ) 1,
      ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)*δ^2*G.energy δ r ≤
        volume.real (segment U V t)-1 := by
  obtain ⟨r,hr,he⟩ := G.secant hδ le_rfl le_rfl ht
  rw [G.unit_chord hU hV,sub_zero] at he
  have hu := G.unit_size hU hV ht
  have hv := LW.growth (by omega : 0<m+2) zero_le_one hu
  rw [one_pow,one_pow,mul_one,show size U V t^(m+2)=volume.real (segment U V t) from
    CX.rroot measureReal_nonneg (by omega)] at hv
  refine ⟨r,hr,le_trans ?_ hv⟩
  rw [he,add_sub_cancel_left]
  have hx := G.nn δ hr
  have ht₀ := ht.1
  have ht₁ := sub_pos.mpr ht.2
  have hy := mul_le_mul_of_nonneg_left (G.unit_size hU hV hr)
    (show 0≤((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)*δ^2*G.energy δ r by positivity)
  linarith only [hy]

end Data

end Planar.ON
