import BDWNarrow
import BDOBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}

open BDF BDO

def amount (n : ℕ) (h m b a : ι → ℝ) (δ : ℝ) (i : ι) :=
  if h i=0 ∧ b i<0 ∧ a i/b i<1 then
    m i * (-b i)/((n+1:ℕ):ℝ) *
      ((min 1 (max 0 (1-δ)))^(n+1) - (min 1 (max 0 (max δ (a i/b i))))^(n+1))
  else 0

omit [Fintype ι] in
theorem amount_zero (n : ℕ) (h m b a : ι → ℝ) (i : ι) :
    amount n h m b a 0 i=BDO.gain n h m b a i := by
  unfold amount BDO.gain BDS.fraction BDS.depth
  by_cases hh : h i=0
  · by_cases hb : b i<0
    · simp only [hh,hb,true_and,if_true,sub_zero,max_eq_left (neg_pos.mpr hb).le,
        max_eq_right zero_le_one,min_self,one_pow,←max_assoc,max_self]
      split
      · rfl
      next ht =>
        rw [min_eq_left ((le_of_not_gt ht).trans (le_max_right _ _)),one_pow,sub_self,mul_zero]
    simp [hb]
  simp [hh]

theorem narrow_limit (hk : IsCompact K) (hf : Facets K l h m) (b a : ι → ℝ) (i : ι) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Tendsto (fun t => volume.real (narrow l h b a δ i t)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (amount n h m b a δ i)) := by
  by_cases hj : h i=0 ∧ b i<0 ∧ a i/b i<1
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
        (show (0:ℝ)<1/2 by norm_num)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hj.2.2))] with δ hδ hδ'
    have hn : max δ (a i/b i)≤1-δ :=
      max_le (by linarith only [show δ<1/2 from hδ]) (by linarith only [show δ<1-a i/b i from hδ'])
    have he : inset b a i δ i=b i := if_pos rfl
    have ht := band_limit hk hf hj.1 (he.trans_lt hj.2.1) hn
    simp only [he] at ht
    simpa only [narrow,amount,if_pos hj] using ht
  simp [narrow,amount,hj,tendsto_const_nhds]

omit [Fintype ι] in
theorem amount_cont (n : ℕ) (h m b a : ι → ℝ) (i : ι) :
    Continuous (fun δ => amount n h m b a δ i) := by
  by_cases hj : h i=0 ∧ b i<0 ∧ a i/b i<1 <;> simp only [amount,hj,true_and,if_true,if_false] <;> fun_prop

end Planar.BDW
