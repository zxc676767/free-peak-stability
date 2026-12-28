import IIRClose
import IACContinuous
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IIR
open Dimension ND NP NJ OP OQ BL HG QA KY IAC
variable {n : ℕ} {C U K : Set (Space n)} {p : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F A B G : Dir n → ℝ} {ω : Dir n} {D E : Dual n → ℝ}

variable [Nontrivial (Space n)]
variable (hn : 0<n) (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : OQ.Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hp : p∈K) (hZ : Tendsto Z atTop (𝓝 p)) (hf : MemLp F 2 (σ n))
    (hF : ICX.Factored K F)
    (hv : Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) F ω ∂σ n) atTop (𝓝 0))
include hn hk hi hs hS hd ht hp hZ hf hF hv

theorem smooth (hc : Continuous D) (hsign : ∀ l, l p=1 → 0≤D l)
    (hb : Continuous E) (hnB : ∀ l, E l≤0) :
    Possible K S d Z (F+field K D+IBG.edge K p E) := by
  have hi' := hf.add (field_square hk hi hc)
  refine close hn hk hi hs hS ((hi'.add (IBG.edge_square hk hi hp hb)).integrable
    (by norm_num)) ?_
  intro e he
  obtain ⟨r,hr,hw⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r from self_mem_nhdsWithin).and
    ((IBG.power_limit hn hk hi hp hb).eventually_lt_const he)).exists
  obtain ⟨ha,hg,hg',hg₀⟩ := IBG.smooth_data hk hp hr
  have hl := spatial_square hk hi p hb ha
  have hq := ((QC.rate_int hk hi hl).const_mul (n:ℝ)).sub
    ((QC.rate_int hk hi (IBG.edge_square hk hi hp hb)).const_mul (n:ℝ))
  refine ⟨_,fun ω => |(n:ℝ)*power K ω*spatial_field K p E (IBG.smooth K p r) ω -
    (n:ℝ)*power K ω*IBG.edge K p E ω|,(hi'.add hl).integrable (by norm_num),?_,?_,hw,?_⟩
  · simpa only [mul_assoc] using hq.abs
  · intro ω
    simp only [Pi.add_apply,add_sub_add_left_eq_sub,mul_sub]
    exact (abs_sub_comm _ _).le
  · intro a h
    have hm : ∀ᵐ ω ∂σ n, nu K 0 ω p=1 → 0≤field K D ω :=
      Eventually.of_forall fun ω => hsign _
    filter_upwards [continuous_fit hn hk hi hs hS hd ht hp hZ hc hf hm hv hb hnB ha hg hg' hg₀
      (approx hk hi (hf.integrable (by norm_num)) hF) a h] with j hj
    obtain ⟨U,hu,hz,hp',hd',hl'⟩ := hj
    exact ⟨U,⟨hu,hz,hp',hd'⟩,hl'⟩
end Planar.IIR