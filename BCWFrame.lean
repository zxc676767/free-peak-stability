import BCNResult
import BCFResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCW
open Dimension ND Ref HG BAP BBF NP
variable {n : ℕ} {s c d y t a z β r u C : ℝ} {K P W A : Set (Space (n+1))}
    {F G : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {l : Dual (n+1)} {b D R : ℕ → ℝ} {Z : ℕ → Space (n+1)}

variable {ι : Type*} [Fintype ι] {v : ι → Dual (n+1)} {h g m z₀ : ι → ℝ}
    {L : ℕ → Set (Space (n+1))} {G₀ H₀ : ℕ → Space (n+1) → ℝ}
    {q : ι → Space (n+1)} {o : Space (n+1)} {E : ι → NI.Chart n}


def Facets (K : Set (Space (n+1))) (v : ι → Dual (n+1)) (h m : ι → ℝ) : Prop :=
  (∀ x, x∈K ↔ ∀ i, v i x≤h i) ∧
  ∃ (q : ι → Space (n+1)) (o : Space (n+1)) (E : ι → NI.Chart n) (z₀ : ι → ℝ),
    (∀ i, v i o<h i) ∧ (∀ i, v i (q i)=h i) ∧
    (∀ i j, j≠i → v j (q i)<h j) ∧
    (∀ i, 0<z₀ i) ∧ (∀ i, Jacobian (E i) (z₀ i)) ∧
    (∀ i x, (E i x).1=v i x) ∧
    ∀ i, m i = volume.real (BCF.tangential (E i) (BCF.face K (v i) (h i)))/z₀ i

omit [Fintype ι] in
theorem facets_exist (hk : PR.Solid K) (hh : ∀ x, x∈K ↔ ∀ i, v i x≤h i)
    (hi : ∀ i, ∃ x, (∀ j, j≠i → v j x≤h j) ∧ h i<v i x) :
    ∃ m, Facets K v h m := by
  obtain ⟨q,hq,hr,hv⟩ := BCN.irredundant hk hh hi
  obtain ⟨o,E,z₀,ha,hz,hj,he⟩ := BCN.charts hk hh hq hr hv
  exact ⟨fun i => volume.real (BCF.tangential (E i) (BCF.face K (v i) (h i)))/z₀ i,
    hh,q,o,E,z₀,ha,hq,hr,hz,hj,he,fun _ => rfl⟩

omit [Fintype ι] in
theorem weights (hf : Facets K v h m) (i : ι) : 0≤m i := by
  obtain ⟨_,_,_,_,_,_,_,_,hz,_,_,hm⟩ := hf
  rw [hm]
  exact div_nonneg measureReal_nonneg (hz i).le

end Planar.BCW
