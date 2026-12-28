import OVLink
import MDResult
import OQSwitch
import OQObserve

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OV
open Dimension ND NP NJ OQ OR OP
variable {n : ℕ} {A B C K : Set (Space n)} {r R d D k ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ : ℕ → ℝ} {ω : Dir n} {F : Dir n → ℝ}

variable {W : ℕ → Set (Space n)} {α β : ℕ → ℝ} {x : ℝ}

private theorem bounded_end (hk : PR.Solid K) (hz : 0 ∈ interior K)
    (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j))
    (hU : Near K U) (hV : Near K V)
    (hx : 0 < x) (ha : Tendsto α atTop (𝓝 x)) (hb : Tendsto β atTop (𝓝 1))
    (hs : ∀ᶠ j in atTop, ON.segment (U j) (β j • W j) (α j) ⊆ V j) :
    ∃ R : ℝ, ∀ᶠ j in atTop, W j ⊆ closedBall 0 R := by
  obtain ⟨B,hB⟩ := hk.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  have h₀ := MD.inside hk.compact hk.nonempty hu hU isCompact_singleton
    (singleton_subset_iff.mpr hz)
  have hd : Disjoint (ball (0:Space n) (B+1))ᶜ K := by
    rw [Set.disjoint_left]
    intro y hy hy'
    apply hy
    rw [mem_ball, dist_zero_right]
    exact lt_add_of_le_of_pos (hB y hy') zero_lt_one
  have h₁ := MD.outside hk.compact hk.nonempty hv hV isOpen_ball.isClosed_compl hd
  have ht := ha.mul hb
  rw [mul_one] at ht
  refine ⟨(B+1)/(x/2),?_⟩
  filter_upwards [h₀,h₁,hs,ht.eventually_const_lt (half_lt_self hx)] with j hj hj' hsub hα
  intro z hzw
  have hu' : (0:Space n) ∈ U j := interior_subset (hj (mem_singleton _))
  have hmem : (1-α j) • (0:Space n) + α j • (β j • z) ∈
      ON.segment (U j) (β j • W j) (α j) :=
    Set.add_mem_add (Set.smul_mem_smul_set hu')
      (Set.smul_mem_smul_set (Set.smul_mem_smul_set hzw))
  have hball : (1-α j) • (0:Space n) + α j • (β j • z) ∈ ball 0 (B+1) := by
    by_contra hn
    exact Set.disjoint_left.mp hj' hn (hsub hmem)
  rw [smul_zero,zero_add,smul_smul,mem_ball,dist_zero_right,norm_smul,
    Real.norm_of_nonneg ((half_pos hx).trans hα).le] at hball
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ (half_pos hx),mul_comm]
  exact (mul_le_mul_of_nonneg_right hα.le (norm_nonneg _)).trans hball.le

private theorem inside_end (hk : PR.Solid K) (hc : PR.Solid C)
    (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j)) (hw : ∀ j, PR.Solid (W j))
    (hU : Near K U) (hV : Near K V) (hW : Near C W)
    (hx : 0 < x) (ha : Tendsto α atTop (𝓝 x)) (hb : Tendsto β atTop (𝓝 1))
    (hs : ∀ᶠ j in atTop, ON.segment (U j) (β j • W j) (α j) ⊆ V j) :
    C ⊆ K := by
  apply subset_support hc hk
  intro p
  have hp : Tendsto (fun _ : ℕ => p) atTop (𝓝 p) := tendsto_const_nhds
  have hh : (1-x)*supVal K p + x*(1*supVal C p) ≤ supVal K p := by
    apply le_of_tendsto_of_tendsto
      (((tendsto_const_nhds.sub ha).mul (hU.support_limit hk hu hp)).add
        (ha.mul (hb.mul (hW.support_limit hc hw hp)))) (hV.support_limit hk hv hp)
    filter_upwards [hs] with j hj
    obtain ⟨a,ha',ea,_⟩ := sup_bound (hu j) p
    obtain ⟨b,hb',eb,_⟩ := sup_bound (hw j) p
    have hmem : (1-α j) • a + α j • (β j • b) ∈ ON.segment (U j) (β j • W j) (α j) :=
      Set.add_mem_add (Set.smul_mem_smul_set ha')
        (Set.smul_mem_smul_set (Set.smul_mem_smul_set hb'))
    simpa only [map_add,map_smul,smul_eq_mul,ea,eb] using sup_mem (hv j) (hj hmem) p
  exact le_of_mul_le_mul_left (by linarith only [hh] : x * supVal C p ≤ x * supVal K p) hx

/-- An intermediate section and the initial section approach the same body.
A positive limiting interpolation parameter and convergence of the other endpoint's
volume to one then force that endpoint to approach the same body. -/
theorem near_end (hk : PR.Solid K) (hz : 0 ∈ interior K) (hk' : volume.real K = 1)
    (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j)) (hw : ∀ j, PR.Solid (W j))
    (hU : Near K U) (hV : Near K V) (hw' : Tendsto (fun j => volume.real (W j)) atTop (𝓝 1))
    (hx : 0 < x) (ha : Tendsto α atTop (𝓝 x)) (hb : Tendsto β atTop (𝓝 1))
    (hs : ∀ᶠ j in atTop, ON.segment (U j) (β j • W j) (α j) ⊆ V j) :
    Near K W := by
  obtain ⟨R,hR⟩ := bounded_end hk hz hu hv hU hV hx ha hb hs
  unfold Near
  apply tendsto_of_subseq_tendsto
  intro q hq
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hq.eventually hR)
  let p := fun j => q (j+N)
  have hp : Tendsto p atTop atTop := hq.comp (tendsto_add_atTop_nat N)
  obtain ⟨φ,Z,hφ,hz',_,hvol,hn,_⟩ := MD.compactness (C:=W ∘ p) (R:=R)
    (fun j => hw (p j)) (fun j => hN (j+N) (Nat.le_add_left _ _)) (hw'.comp hp)
  have hℓ := hp.comp hφ.tendsto_atTop
  unfold Near at hU hV
  have hsub : Z ⊆ K := inside_end (U:=U ∘ (p ∘ φ)) (V:=V ∘ (p ∘ φ)) (W:=W ∘ (p ∘ φ))
    hk hz' (fun _ => hu _) (fun _ => hv _) (fun _ => hw _)
    (hU.comp hℓ) (hV.comp hℓ) hn hx (ha.comp hℓ) (hb.comp hℓ) (hℓ.eventually hs)
  have he := hk.eq_of_subset hz'.compact hsub (hk'.trans hvol.symm).le
  refine ⟨fun j => φ j+N,?_⟩
  rw [he]
  exact hn

end Planar.OV
