import IIRFactored
import IACDiagonal
import ICYResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IIR
open Dimension ND NP NJ OP OQ BL HG QA KY IAC
variable {n : ℕ} {C U K : Set (Space n)} {p : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F A B G : Dir n → ℝ} {ω : Dir n} {D E : Dual n → ℝ}

variable [Nontrivial (Space n)] {s c t : ℝ} {J : ℕ → Set (Space n)}

theorem trial (hn : 1<n) (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : OQ.Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hp : p∈K) (hZ : Tendsto Z atTop (𝓝 p)) (hf : MemLp F 2 (σ n))
    (hF : ICX.Factored K F)
    (hv : Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) F ω ∂σ n) atTop (𝓝 0))
    (hscale : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (hg : Integrable G (σ n))
    (hG : ICX.Factored K G) :
    Possible K S d Z (fun ω => F ω + ICY.trial K p s c G ω) := by
  have hm := (ICW.mask_compact hi hk p).measurableSet
  have ha := ICY.profile_sign hn hscale hc G (ICW.supportMask K p)
  exact factored (by omega) hk hi hs hS hd ht hp hZ hf hF hv
    (ICY.alpha_int hg hm s c) (ICY.alpha_factored hk hi hG p s c)
    (ICY.slope_int hg hm s c) (ICY.slope_factored hk hi hG p s c)
    ((ae_restrict_mem hm).mono fun ω hω => (ha ω).1 hω) (Eventually.of_forall fun ω => (ha ω).2)

theorem aligned (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (h : OP.Aligned K S H J d F) (hF : ICX.Factored K F)
    (ht : t∈Icc (0:ℝ) 1) (hm : ∀ᶠ j in atTop, Z j∈ON.segment (S j) (H j) t)
    (hZ : Tendsto Z atTop (𝓝 p)) (hc : c∈Ioo (-1:ℝ) 1) (b : ℝ) (x : Space n) :
    ∃ U : ℕ → Set (Space n),
      (∀ᶠ j in atTop, PR.Solid (U j) ∧ 0∈interior (U j) ∧ Z j∈U j) ∧
      OQ.Near K U ∧
      Tendsto (fun j => ∫ ω, price K (J j) (U j) (d j)
        (fun ω => (2*t-1)*F ω + ICY.trial K p s c (ICY.raw K F b x) ω) ω ∂σ n) atTop (𝓝 0) := by
  have hl : ICX.Factored K (fun ω => (2*t-1)*F ω) := by
    obtain ⟨g,hg,he⟩ := hF
    exact ⟨fun l => (2*t-1)*g l,measurable_const.mul hg,he.mono fun _ hw => congrArg (fun u => (2*t-1)*u) hw⟩
  exact (trial hn h.body h.center (aligned_bodies h) h.nearC h.pos h.scale
    (segment_mem h ht hm hZ) hZ (h.square.const_mul _) hl (aligned_violation h ht hm) hs hc
    (ICY.raw_int (by omega) h.body h.center (h.square.integrable (by norm_num)) b x)
    (ICY.raw_factored hF b x)).diagonal
end Planar.IIR