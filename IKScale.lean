import IACFocus
import IBNResult
import ICYVolume
import IIRTrial
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IK
open Dimension ND NP NJ OP OQ BL HG QA KY IAC
variable {n : ℕ} {C U K : Set (Space n)} {p : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F A B G : Dir n → ℝ} {ω : Dir n} {D E : Dual n → ℝ}

variable {J : ℕ → Set (Space n)} {r s c k : ℝ} {a : ℕ → ℝ}

theorem sub (h : OP.Aligned K S H J d F) {l : ℕ → ℕ} (hl : StrictMono l) :
    OP.Aligned K (S ∘ l) (H ∘ l) (J ∘ l) (d ∘ l) F := by
  obtain ⟨M,hM,hd⟩ := h.deficit
  obtain ⟨D,hD,hq⟩ := h.quadratic
  have ht := hl.tendsto_atTop
  exact ⟨h.body,h.center,h.unit,fun j => h.left (l j),fun j => h.right (l j),
    fun j => h.unitA (l j),fun j => h.unitB (l j),fun j => h.pos (l j),
    h.scale.comp ht,fun j => h.midpoint (l j),h.nearA.comp ht,h.nearB.comp ht,h.nearC.comp ht,
    ht.eventually h.pair,⟨M,hM,fun j => hd (l j)⟩,⟨D,hD,ht.eventually hq⟩,h.square,h.trace.comp ht⟩

theorem scale {y : ℝ} (hf : ICX.Factored K F) :
    ICX.Factored K (fun ω => y*F ω) := by
  obtain ⟨g,hg,he⟩ := hf
  exact ⟨fun l => y*g l,measurable_const.mul hg,he.mono fun _ hw => congrArg (fun u => y*u) hw⟩

theorem scaled_trial [Nontrivial (Space n)] (hn : 1<n)
    (h : OP.Aligned K S H J d F) (hf : ICX.Factored K F)
    (hp : p∈K) (hZ : Tendsto Z atTop (𝓝 p))
    (hv : Tendsto (fun j => ∫ ω, violation (J j) (Z j) (d j) (fun w => k*F w) ω ∂σ n)
      atTop (𝓝 0)) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hg : Integrable G (σ n)) (hG : ICX.Factored K G) {y : ℝ} (hy : 0≤y) :
    IIR.Possible K J d Z (fun ω => k*F ω + y*ICY.trial K p s c G ω) := by
  have hm := (ICW.mask_compact h.center h.body p).measurableSet
  have ha := ICY.profile_sign hn hs hc G (ICW.supportMask K p)
  have hh := IIR.factored (by omega) h.body h.center (aligned_bodies h) h.nearC h.pos h.scale
    hp hZ (h.square.const_mul k) (scale hf) hv
    ((ICY.alpha_int hg hm s c).const_mul y) (scale (ICY.alpha_factored h.body h.center hG p s c))
    ((ICY.slope_int hg hm s c).const_mul y) (scale (ICY.slope_factored h.body h.center hG p s c))
    ((ae_restrict_mem hm).mono fun ω hω => mul_nonneg hy ((ha ω).1 hω))
    (Eventually.of_forall fun ω => mul_nonpos_of_nonneg_of_nonpos hy (ha ω).2)
  simpa only [ICY.trial,mul_add,mul_left_comm y] using hh
end Planar.IK