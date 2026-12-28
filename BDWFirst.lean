import BDWBase
import BDFArea
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}


theorem first (hk : IsCompact K) (hf : Facets K l h m) (b : ι → ℝ) :
    Tendsto (fun t : ℝ => (volume.real (body l h b t)-volume.real K)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (∑ i,m i*b i)) := by
  obtain ⟨rfl,⟨p,hp⟩,hi⟩ := geometry hf
  obtain ⟨_,_,_,E,z,_,_,_,hz,hj,he,hm⟩ := hf
  let F : ∀ i, NN.Frame (l i) := fun i => ⟨E i,he i,z i,hz i,hj i⟩
  have hq (i) : (F i).area h=m i := by
    rw [hm,NN.Frame.area,←BDF.chart_eq]
    rfl
  simpa only [hq,mul_comm (b _) (m _)] using NN.first F hk hp hi b

theorem subtract {U V : ℝ → Set (Space (n+1))} {q r : ℝ}
    (hu : Tendsto (fun t => (volume.real (U t)-volume.real K)/t) (𝓝[>] (0:ℝ)) (𝓝 q))
    (hv : Tendsto (fun t => (volume.real (V t)-volume.real K)/t) (𝓝[>] (0:ℝ)) (𝓝 r))
    (hh : ∀ᶠ t in 𝓝[>] (0:ℝ), IsCompact (U t) ∧ IsCompact (V t) ∧ V t⊆U t) :
    Tendsto (fun t => volume.real (U t \ V t)/t) (𝓝[>] (0:ℝ)) (𝓝 (q-r)) := by
  refine (hu.sub hv).congr' ?_
  filter_upwards [hh] with t ht
  rw [measureReal_diff ht.2.2 ht.2.1.measurableSet ht.1.measure_lt_top.ne,←sub_div]
  ring

end Planar.BDW
