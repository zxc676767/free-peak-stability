import BDZCut
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDZ
variable {w L R I E : ℝ} {d a r e J : ℕ → ℝ}

open Dimension ND NP NJ BCW BAV BBF
variable {m : ℕ} {s ε η : ℝ}

theorem positive (hs : 0<1+((m+2:ℕ):ℝ)*s) : 0<BDP.C m s := by
  have hn : 1<m+2 := by omega
  have he : (1/4:ℝ)∈Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have ht : (1/2:ℝ)∈Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨b,hf⟩ := cut_facets (m:=m) he
  have hk := cut_solid hn he
  have hz := interior_subset (cut_interior hn he)
  have hg := BDP.bound hs hk hz (cut_solid hn ht) hf
  by_contra! hb
  rw [le_antisymm hb (BDP.nonneg _ _),mul_zero,zero_mul] at hg
  let g := fun i => supVal (cut (m+2) (1/2)) (normal i)
  obtain ⟨a,x,hx⟩ := (BCQ.marked hn hs (weights hf) normal (bound (1/4)) g).1.1
  have hc : (0:ℝ)∈Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have hv := le_antisymm hg ((BCL.nonneg hn hs hc (weights hf) g a x).trans (hx _ hc))
  obtain ⟨a,x,h⟩ := (BCV.zero hn hs (weights hf) _ _ _).mp hv
  exact mismatch ht (by norm_num : (1/4:ℝ)≠1/2) a x fun i =>
    h i (BCU.positive (OP.center_body hk 0).compact hf i)

end Planar.BDZ
