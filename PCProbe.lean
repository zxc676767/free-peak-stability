import PCGauge
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open JGTV
/-- A two-level test for the true free-peak distance. Both gauge
scales and the comparison peak disappear under volume normalization. -/
theorem pair (hf : Law s f) (hg : Law s g) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (he : BL.mean g = Center.mu n s)
    (hm : M₀≤M f) (h₁ : 0<M₀) (hl : 0<l)
    (hr : ∀ y∈Ioo (1:ℝ) 4, l≤volRadius (level f y)) :
    ∃ z : Space n, ∃ a∈Ioo (1:ℝ) 2, ∃ b∈Ioo (3:ℝ) 4,
      delta (chart (level f a) z) (chart (level f b) z) ≤
        4*((2*tv f g)/(l^n*(M₀*Real.exp (-4)))) := by
  obtain ⟨z,W,hW,h₀,_,he'⟩ := (TD.gauges hn hs hg.M_eq.1).mp ⟨hg,rfl,he⟩
  obtain ⟨a,ha,A,hA,h₃⟩ := good_level hf hg hW h₀ he' hm h₁ hl hr
    (le_refl 1) (by norm_num)
  obtain ⟨b,hb,B,hB,h₄⟩ := good_level hf hg hW h₀ he' hm h₁ hl hr
    (by norm_num : (1:ℝ)≤3) le_rfl
  norm_num at ha hb
  have hu : PR.Solid (level f a) :=
    ⟨hf.level_compact _,hf.level_convex _,hf.vol_pos (zero_lt_one.trans ha.1)⟩
  have hv : PR.Solid (level f b) :=
    ⟨hf.level_compact _,hf.level_convex _,hf.vol_pos (by linarith only [hb.1])⟩
  refine ⟨z,a,ha,b,hb,?_⟩
  simpa only [mul_zero,add_zero] using nested_estimate (chart_compact hu z)
    (chart_compact hv z) (ray_compact hW hA) (ray_compact hW hB)
    (ray_nested hW h₀ hA hB) h₃ h₄ (q:=0)
    (by rw [chart_vol hn hu,sub_self,abs_zero]) (by rw [chart_vol hn hv,sub_self,abs_zero])

theorem tv_lower (hf : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hm : M₀≤M f) (h₁ : 0<M₀) (hl : 0<l)
    (hr : ∀ y∈Ioo (1:ℝ) 4, l≤volRadius (level f y))
    (hc : ∀ (z : Space n), ∀ a∈Ioo (1:ℝ) 2, ∀ b∈Ioo (3:ℝ) 4,
      c≤delta (chart (level f a) z) (chart (level f b) z)) :
    c*(l^n*(M₀*Real.exp (-4)))/8≤FP.dist s f := by
  apply FP.lower hf hn hs
  intro g hg he
  obtain ⟨z,a,ha,b,hb,hδ⟩ := pair hf hg hn hs he hm h₁ hl hr
  have hh := (hc z a ha b hb).trans hδ
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)] at hh
  linarith only [hh]

end Planar.PC