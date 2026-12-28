import BEIResult
import BEIRead
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEI
open Dimension NI ND NP NJ ON OQ
variable {m : ℕ} {K A X : Set (Space (m+2))} {M τ t R : ℝ}
  {U V : ℕ → Set (Space (m+2))}

section Fixed
variable {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {μ α w : ι → ℝ}

theorem drift (hk : PR.Solid K) (h₁ : volume.real K=1)
    (hf : BCW.Facets K l (fun _ => 1) μ)
    (hx : PR.Solid X) (hg : BCW.Facets X l w (fun i => (1-τ*α i)*μ i))
    (ham : ∀ i, |α i|≤M) (hb : ∑ i, μ i*α i=0)
    (ht : 0<τ) (he : ∀ p, supVal K p=1 → |supVal X p-1|≤t) :
    |(BEM.lin K X/((m+2:ℕ):ℝ)-volume.real X)/τ|≤M*t := by
  have hh (i) := he _ (BEH.read hk hf i)
  have hd : |∑ i, μ i*α i*supVal X (l i)| ≤ ((m+2:ℕ):ℝ)*(M*t) := by
    have hw : ∑ i, μ i*α i*(supVal X (l i)-1) = ∑ i, μ i*α i*supVal X (l i) := by
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hb,sub_zero]
    rw [←hw,←BEH.sum hk h₁ hf,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul,abs_mul,abs_of_nonneg (BCW.weights hf i),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ham i) (hh i) (abs_nonneg _)
      ((abs_nonneg _).trans (ham i))) (BCW.weights hf i)
  let N := ((m+2:ℕ):ℝ)
  have hn : 0<N := by unfold N; positivity
  have hu : (BEM.lin K X/N-volume.real X)/τ=(∑ i, μ i*α i*supVal X (l i))/N := by
    rw [div_eq_div_iff ht.ne' hn.ne',mul_comm,mul_comm _ τ]
    exact (BEH.charge hk hf hx hg).symm
  rw [hu,abs_div,abs_of_pos hn,div_le_iff₀ hn,mul_comm]
  exact hd

end Fixed

section Moving

variable {ι : ℕ → Type} [∀ j, Fintype (ι j)]
  {l : ∀ j, ι j → Dual (m+2)} {μ α w : ∀ j, ι j → ℝ} {T : ℕ → ℝ}

theorem small (hk : PR.Solid K) (hi : 0∈interior K)
    (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j))
    (hU : Near K U) (hV : Near K V) (h₁ : ∀ j, volume.real (U j)=1)
    (hf : ∀ j, BCW.Facets (U j) (l j) (fun _ => 1) (μ j))
    (hg : ∀ j, BCW.Facets (V j) (l j) (w j) (fun i => (1-T j*α j i)*μ j i))
    (ham : ∀ j i, |α j i|≤M) (hb : ∀ j, ∑ i, μ j i*α j i=0)
    (ht : ∀ j, 0<T j) :
    Tendsto (fun j => (BEM.lin (U j) (V j)/((m+2:ℕ):ℝ)-volume.real (V j))/T j)
      atTop (𝓝 0) := by
  obtain ⟨e,he,hr⟩ := uniform hk hi hu hv hU hV
  have hl := he.const_mul M
  rw [mul_zero] at hl
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => abs_nonneg _)
  exact hr.mono fun j hj => drift (hu j) (h₁ j) (hf j) (hv j) (hg j)
    (ham j) (hb j) (ht j) hj

end Moving

end Planar.BEI
