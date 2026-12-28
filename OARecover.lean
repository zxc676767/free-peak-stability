import OASpanNu
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension NP NJ
variable {n : ℕ}

theorem apply_limit {u : ℕ → Dual n} {v : ℕ → Space n} {p : Dual n} {x : Space n}
    (hu : Tendsto u atTop (𝓝 p)) (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun j => u j (v j)) atTop (𝓝 (p x)) :=
  ((show Continuous (fun y : Dual n × Space n => y.1 y.2) from
    continuous_fst.clm_apply continuous_snd).tendsto _).comp (hu.prodMk_nhds hv)

theorem compact_shift {K : Set (Space n)} {z : Space n} {U : ℕ → Dir n → Dual n}
    {v : ℕ → Space n} {g : Dir n → ℝ}
    (hn : 0<n) (hK : PR.Solid K) (hz : z∈interior K)
    (hu : ∀ᵐ ω ∂σ n, Tendsto (fun j => U j ω) atTop (𝓝 (nu K z ω)))
    (hv : ∀ᵐ ω ∂σ n, Tendsto (fun j => U j ω (v j)) atTop (𝓝 (g ω))) :
    ∃ (l : ℕ → ℕ) (x : Space n), StrictMono l ∧ Tendsto (v ∘ l) atTop (𝓝 x) := by
  let b (j) := (1+‖v j‖)⁻¹
  let y (j) := b j • v j
  have hb (j) : 0 < b j := by unfold b; positivity
  have he (j) : ‖y j‖+b j=1 := by
    rw [show y j=b j • v j from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (hb j)]
    unfold b
    field_simp
    ring
  have hc := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    (isCompact_closedBall (0:Space n) 1)
  obtain ⟨⟨a,x⟩,_,l,hl,ht⟩ := hc.tendsto_subseq (x:=fun j => (b j,y j)) (by
    intro j
    have h := he j
    refine ⟨⟨(hb j).le,?_⟩,?_⟩
    · linarith only [h,norm_nonneg (y j)]
    simp only [mem_closedBall,dist_zero_right]
    linarith only [h,hb j])
  have ha : Tendsto (fun i => b (l i)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp ht
  have hx : Tendsto (fun i => y (l i)) atTop (𝓝 x) := (continuous_snd.tendsto _).comp ht
  have hnz : a≠0 := by
    intro h
    have hx' : x=0 := by
      apply separating hn hK hz
      filter_upwards [hu,hv] with ω h₁ h₂
      have hy := apply_limit (h₁.comp hl.tendsto_atTop) hx
      have hb' := ha.mul (h₂.comp hl.tendsto_atTop)
      rw [h,zero_mul] at hb'
      apply tendsto_nhds_unique hy
      refine hb'.congr' (Eventually.of_forall (fun j => ?_))
      simp only [Function.comp_apply,y,map_smul,smul_eq_mul]
    have he' : ‖x‖+a=1 := tendsto_nhds_unique (hx.norm.add ha)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun i => (he (l i)).symm)))
    simp [hx',h] at he'
  refine ⟨l,a⁻¹ • x,hl,((ha.inv₀ hnz).smul hx).congr' ?_⟩
  exact Eventually.of_forall (fun j => inv_smul_smul₀ (hb (l j)).ne' (v (l j)))

end Planar.OA
