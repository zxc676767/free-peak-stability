import ONFan
import NNResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

namespace Fan
variable (H : Fan A B L h w)
include H

theorem endpoints : cell L h=A ∧ cell L w=B := by
  have h₀ := H.combined 1 0 zero_le_one le_rfl (by norm_num)
  have h₁ := H.combined 0 1 le_rfl zero_le_one (by norm_num)
  rw [zero_smul,one_smul,add_zero,Set.zero_smul_set H.right.nonempty,one_smul,add_zero] at h₀
  rw [zero_smul,one_smul,zero_add,Set.zero_smul_set H.left.nonempty,one_smul,zero_add] at h₁
  exact ⟨h₀,h₁⟩

theorem fits : Fits L h w := by
  intro t ht
  have he := H.combined 1 t zero_le_one ht.le (by positivity)
  rw [one_smul,one_smul] at he
  rw [H.endpoints.1,H.endpoints.2,he]

theorem path (ht : t∈Icc (0:ℝ) 1) :
    cell L (offset h w t)=segment A B t :=
  H.combined _ _ (sub_nonneg.mpr ht.2) ht.1 (by linarith)

theorem solid (ht : t∈Icc (0:ℝ) 1) : PR.Solid (cell L (offset h w t)) := by
  rcases ht.1.eq_or_lt with he|he
  · rw [←he,offset,sub_zero,one_smul,zero_smul,add_zero,H.endpoints.1];exact H.left
  rw [H.path ht]
  exact solid_mix H.left H.right _ he

theorem proper (b : ι → ℝ) : NN.Proper L b := by
  intro i
  by_contra! he
  apply H.nonzero i
  ext x
  calc
    L i x = b i := he _
    _ = L i 0 := (he _).symm
    _ = 0 := map_zero _

theorem strict (ht : t∈Icc (0:ℝ) 1) :
    ∃ p, ∀ i, L i p<offset h w t i :=
  NN.exists_strict (H.solid ht).compact (H.proper _) (H.solid ht).pos.ne'

omit H in
theorem path_add (h w : ι → ℝ) (t u : ℝ) :
    offset h w (t+u)=offset h w t+u • (w-h) := by
  ext i
  simp only [offset,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Fan

end Planar.ON
