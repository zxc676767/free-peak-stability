import BDWDirected
import BDHResult
import BDTResult
import BCWDistance
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}

open BAV BCQ
variable {F : ℝ → Space (n+1) → ℝ} {D : ℕ → ℝ} {y : ℝ}

theorem level_limit (hk : PR.Solid K) (hz : 0∈K) (hf : Facets K l h m)
    (hp : PR.Solid P) (hg : ∀ i,g i=supVal P (l i))
    (hF : Realizes s K P 0 F) (b : ι → ℝ) (β : ℝ) (x : Space (n+1)) (hy : 0<y) :
    Tendsto (fun d => BDD.pos s β (F d) (trial l h b d) (d • x) d y) (𝓝[>] (0:ℝ))
      (𝓝 (XT.w (n+1) s y * ∑ i,m i * BDS.plus (n+1) (h i) (b i)
        ((g i-l i x-β*h i)*(T s y)⁻¹))) ∧
    Tendsto (fun d => BDD.neg s β (F d) (trial l h b d) (d • x) d y) (𝓝[>] (0:ℝ))
      (𝓝 (XT.w (n+1) s y * ∑ i,m i * BDS.minus (n+1) (h i) (b i)
        ((g i-l i x-β*h i)*(T s y)⁻¹))) := by
  let u := T s y
  have hu := T_pos s hy
  let a := fun i => (g i-l i x-β*h i)*u⁻¹
  have hr : ∀ᶠ d in 𝓝[>] (0:ℝ), 0<u+β*d := by
    have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have ht : Tendsto (fun d : ℝ => u+β*d) (𝓝[>] 0) (𝓝 u) := by
      simpa using (hi.const_mul β).const_add u
    exact ht.eventually_const_lt hu
  obtain ⟨hp',hq'⟩ := directed hk hf hz b a
  obtain ⟨hp₀,hq₀⟩ := BDH.transfer hu
    ((hr.and (tight hk hf b)).mono fun d hd =>
      ⟨BAP.pull_compact hk.compact hp.compact u d hd.1 x,hd.2,compact hk.compact hf a d⟩)
    (BDT.approx hk hf hp hg β x hu) hp' hq' x β
  have h₀ : NJ.center K 0=K := by ext; simp [NJ.center]
  constructor
  · rw [XT.w,mul_assoc]
    refine (hp₀.const_mul (Real.exp (-y))).congr' ?_
    filter_upwards [hr,self_mem_nhdsWithin] with d hd hd'
    rw [BDD.pos,(hF _ hd').2.1 y hy.le,h₀,BDH.cancel hd,mul_div_assoc]
  · rw [XT.w,mul_assoc]
    refine (hq₀.const_mul (Real.exp (-y))).congr' ?_
    filter_upwards [hr,self_mem_nhdsWithin] with d hd hd'
    rw [BDD.neg,(hF _ hd').2.1 y hy.le,h₀,BDH.cancel hd,mul_div_assoc]

end Planar.BDW
