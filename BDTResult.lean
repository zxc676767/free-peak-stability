import BDTScale
import BDTStable
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDT
open Dimension NP NI BCW BDW BAP HG BL
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}

theorem input_defect (hk : PR.Solid K) (hf : Facets K l h m) (hp : PR.Solid P)
    (hg : ∀ i,g i=supVal P (l i)) (β : ℝ) (x : Space (n+1)) (hu : 0<u) :
    Tendsto (fun d => HG.delta (BAP.pull K P u d (u+β*d) x)
      (BDW.body l h (moving l h g β x u d) d)/d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have hR : Tendsto (fun d => u+β*d) (𝓝[>] (0:ℝ)) (𝓝 u) := by
    simpa only [mul_zero,add_zero] using (hi.const_mul β).const_add u
  have hscale : Tendsto (fun d : ℝ => d/u) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_div] using hi.div_const u
    filter_upwards [ht] with d hd
    exact div_pos hd hu
  have hD := (BDW.defect hk hf hp hg).comp hscale
  have hh := (((hD.const_mul (u^(n+1))).div (hR.pow (n+1)) (pow_pos hu _).ne').div_const u)
  simp only [mul_zero,zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [ht,hR.eventually_const_lt hu] with d hd hr
  simp only [Function.comp_apply]
  have he := identity hf hp hg x hu hd hr
  field_simp
  linear_combination u*d*he

/-- After normalization, the Minkowski section and the polytope with the
limiting wall speeds agree up to a symmetric difference of size o(d). -/
theorem approx (hk : PR.Solid K) (hf : BCW.Facets K l h m) (hp : PR.Solid P)
    (hg : ∀ i,g i=supVal P (l i)) (β : ℝ) (x : Space (n+1)) (hu : 0<u) :
    Tendsto (fun d => HG.delta (BAP.pull K P u d (u+β*d) x)
      (BDW.body l h (fun i => (g i-l i x-β*h i)*u⁻¹) d)/d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun d => u+β*d) (𝓝[>] (0:ℝ)) (𝓝 u) := by
    simpa only [mul_zero,add_zero] using (hi.const_mul β).const_add u
  let b := fun i => (g i-l i x-β*h i)*u⁻¹
  have hb (i) : Tendsto (fun d => moving l h g β x u d i) (𝓝[>] (0:ℝ)) (𝓝 (b i)) :=
    (hR.inv₀ hu.ne').const_mul _
  have hh := (input_defect hk hf hp hg β x hu).add
    (stable hk.compact hf (B:=moving l h g β x u) hb)
  rw [zero_add] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact div_nonneg (delta_nn ..) (show 0<d from hd).le
  filter_upwards [self_mem_nhdsWithin,hR.eventually_const_lt hu] with d hd hr
  rw [←add_div]
  exact div_le_div_of_nonneg_right
    (delta_triangle (pull_compact hk.compact hp.compact u d hr x)
      (BDW.compact hk.compact hf _ d) (BDW.compact hk.compact hf b d)) (show 0<d from hd).le

end Planar.BDT
