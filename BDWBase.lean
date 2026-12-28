import BCWFrame
import BCWFan
import NNGradient
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}


def body (l : ι → Dual (n+1)) (h b : ι → ℝ) (t : ℝ) := cell l (h+t • b)
def trial (l : ι → Dual (n+1)) (h b : ι → ℝ) (t : ℝ) := fan (body l h b t)

omit [Fintype ι] in
theorem geometry (hf : Facets K l h m) :
    K=cell l h ∧ (∃ p, ∀ i, l i p<h i) ∧ ∀ i, NI.Facet l h i := by
  obtain ⟨he,q,o,_,_,ho,hq,hs,_⟩ := hf
  exact ⟨Set.ext he,⟨o,ho⟩,fun i => ⟨q i,hq i,hs i⟩⟩

theorem compact (hk : IsCompact K) (hf : Facets K l h m) (b : ι → ℝ) (t : ℝ) :
    IsCompact (body l h b t) := by
  obtain ⟨rfl,⟨p,hp⟩,_⟩ := geometry hf
  exact compact_any hk hp _

theorem solid (hk : PR.Solid K) (hf : Facets K l h m) (b : ι → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), PR.Solid (body l h b t) := by
  obtain ⟨rfl,⟨p,hp⟩,_⟩ := geometry hf
  filter_upwards [(NN.perturb hk.compact hp b).eventually_const_lt hk.pos] with t ht
  exact ⟨compact hk.compact hf b t,NI.convex _ _,ht⟩

omit [Fintype ι] in
theorem heights (hf : Facets K l h m) (hz : 0∈K) (i) : 0≤h i := by
  simpa using (hf.1 0).mp hz i

omit [Fintype ι] in
theorem row (l : ι → Dual (n+1)) (h b : ι → ℝ) (t : ℝ) (x) :
    x∈body l h b t ↔ ∀ i, l i x≤h i+t*b i := Iff.rfl

omit [Fintype ι] in
theorem enlarge (hh : ∀ i, a i≤b i) (ht : 0≤t) :
    body l h a t⊆body l h b t :=
  NI.mono fun i => add_le_add le_rfl (mul_le_mul_of_nonneg_left (hh i) ht)

end Planar.BDW
