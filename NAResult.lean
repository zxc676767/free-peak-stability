import NAModulus
import JDBudget
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NA
open Dimension ND Ref JS HG HI
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

theorem modulus_difference (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    Tendsto (fun ε => envelope n s u v ε/Real.sqrt ε - FP.modulus n s ε/Real.sqrt ε)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,hC,ρ,hρ,hb⟩ := modulus_bound hn hs h
  apply scale_difference (F:=envelope n s u v) (G:=FP.modulus n s)
    (ε:=id) (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e from self_mem_nhdsWithin) (tendsto_id.mono_left nhdsWithin_le_nhds)
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)] with e he he'
  exact hb e ⟨(show 0<e from he).le,he'⟩

theorem coefficient_iff (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (c : ℝ) :
    Tendsto (fun ε => envelope n s u v ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) (𝓝 c) ↔
    Tendsto (fun ε => FP.modulus n s ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) (𝓝 c) :=
  scale_iff (modulus_difference hn hs h)

theorem budget_difference {ι : Type} {l : Filter ι}
    (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    {F : ι → Space n → ℝ} {ε : ι → ℝ} (hf : ∀ᶠ j in l, Law s (F j) ∧ V.errorV s (F j) ≤ ε j)
    (hp : ∀ᶠ j in l, 0<ε j) (he : Tendsto ε l (𝓝 0)) :
    Tendsto (fun j => read s u v (F j)/Real.sqrt (ε j) - FP.dist s (F j)/Real.sqrt (ε j))
      l (𝓝 0) := by
  obtain ⟨C,hC,ρ,hρ,hb⟩ := local_bound hn hs h
  refine scale_difference (F:=fun j => read s u v (F j)) (G:=fun j => FP.dist s (F j))
    hp he ⟨C,hC,?_⟩
  filter_upwards [hf,he.eventually (eventually_lt_nhds hρ)] with j hj hj'
  exact (hb _ hj.1 (hj.2.trans_lt hj')).1.trans (mul_le_mul_of_nonneg_left hj.2 hC.le)

theorem equality_iff {ι : Type} {l : Filter ι}
    (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    {F : ι → Space n → ℝ} {ε : ι → ℝ} (hf : ∀ᶠ j in l, Law s (F j) ∧ V.errorV s (F j) ≤ ε j)
    (hp : ∀ᶠ j in l, 0<ε j) (he : Tendsto ε l (𝓝 0)) (c : ℝ) :
    Tendsto (fun j => FP.dist s (F j)/Real.sqrt (ε j)) l (𝓝 c) ↔
    Tendsto (fun j => read s u v (F j)/Real.sqrt (ε j)) l (𝓝 c) :=
  (scale_iff (F:=fun j => read s u v (F j)/Real.sqrt (ε j))
    (G:=fun j => FP.dist s (F j)/Real.sqrt (ε j))
    (budget_difference hn hs h hf hp he)).symm
end Planar.NA
