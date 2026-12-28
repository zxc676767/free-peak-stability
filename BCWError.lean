import BCWFlat
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCW
open Dimension ND Ref HG BAP BBF NP
variable {n : ℕ} {s c d y t a z β r u C : ℝ} {K P W A : Set (Space (n+1))}
    {F G : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {l : Dual (n+1)} {b D R : ℕ → ℝ} {Z : ℕ → Space (n+1)}


theorem mass_diff (ha : IsCompact A) (hw : IsCompact W)
    {U V : Set (Space (n+1))} (h : ∀ x∈A, x∉W → (x∈U ↔ x∈V)) :
    |volume.real (A∩U)-volume.real (A∩V)| ≤ volume.real W := by
  have aux {S T : Set (Space (n+1))} (hh : ∀ x∈A, x∉W → x∈S → x∈T) :
      volume.real (A∩S) ≤ volume.real W + volume.real (A∩T) := by
    have hm : volume (W ∪ (A∩T)) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (union_subset_union (Subset.refl W)
        inter_subset_left)) (hw.union ha).measure_lt_top)
    refine (measureReal_mono ?_ hm).trans (measureReal_union_le _ _)
    intro v hv
    by_cases h' : v∈W
    · exact Or.inl h'
    exact Or.inr ⟨hv.1,hh v hv.1 h' hv.2⟩
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add.mpr (aux (fun x hx h' => (h x hx h').mp)),
    sub_le_iff_le_add.mpr (aux (fun x hx h' => (h x hx h').mpr))⟩

theorem vanishes (hn : 1<n+1) (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0))
    (hC : 0<C) (W : Set (Space (n+1))) :
    Tendsto (fun j => volume.real ((C*D j) • W)/D j) atTop (𝓝 0) := by
  have h := ((hD.pow n).const_mul (C^(n+1))).mul_const (volume.real W)
  rw [zero_pow (show n≠0 by omega),mul_zero,zero_mul] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [NI.smul_volume _ (mul_pos hC (hd j)).le,mul_pow,pow_succ (D j)]
  have hj := hd j
  field_simp
  ring

end Planar.BCW
