import OKDownLayer


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {g p q : E → ℝ}

structure Compression (s : ℝ) (f p : E → ℝ) : Prop where
  src : Law s f
  dst : Law s p
  peak : M f=M p
  levels : ∀ y>0, Compressed (level f y) (level p y)

theorem Compression.slices (h : Compression s f p) (ha : 0<a) :
    ∀ᵐ y : ℝ, Compressed (HI.slice f a y) (HI.slice p a y) := by
  let d := Real.log (M f/a)
  have hn : ∀ᵐ y : ℝ, y≠ -d := by rw [ae_iff];simp
  have hp := h.src.M_eq.1
  filter_upwards [hn] with y hy
  have he : M f*Real.exp (-(d+y))=a*Real.exp (-y) := by
    rw [neg_add,Real.exp_add,Real.exp_neg d,Real.exp_log (div_pos hp ha)]
    field_simp
  have h₁ : HI.slice f a y=HI.slice f (M f) (d+y) := by simp only [HI.slice,he]
  have h₂ : HI.slice p a y=HI.slice p (M p) (d+y) := by simp only [HI.slice,← h.peak,he]
  rw [h₁,h₂]
  rcases lt_or_gt_of_ne hy with h'|h'
  · have hx : d+y<0 := by linarith only [h']
    rw [JGTV.no_above h.src hx,JGTV.no_above h.dst hx]
    exact compressed_empty
  exact h.levels _ (by linarith only [h'])

theorem Compression.tv (h : Compression s f p) (k : Compression s g q) : BL.tv p q ≤ BL.tv f g := by
  have hp := h.src.M_eq.1
  obtain ⟨hi,he⟩ := HI.height_tv hp h.src k.src
  obtain ⟨hj,he'⟩ := HI.height_tv hp h.dst k.dst
  have hw : (∫ y, HI.gap (M f) p q y) ≤ ∫ y, HI.gap (M f) f g y := by
    apply integral_mono_ae hj hi
    filter_upwards [h.slices hp,k.slices hp] with y h₁ h₂
    rw [HI.gap_slice hp h.dst k.dst,HI.gap_slice hp h.src k.src]
    exact mul_le_mul_of_nonneg_right (h₁.delta h₂) (mul_pos hp (Real.exp_pos _)).le
  linarith only [he,he',hw]

theorem compressed_gauge (hs : 0<1+2*s) (hg : Law s g) (he : mean g=Center.mu 2 s) :
    ∃ q, Compression s g q ∧ mean q=Center.mu 2 s := by
  have hp := hg.M_eq.1
  obtain ⟨z,K,hK,h₀,hv,hG⟩ := (TD.gauges (by decide) (adm hs) hp).mp ⟨hg,rfl,he⟩
  have hd := down_solid hK
  have hz := down_zero h₀
  rw [← down_vol hK.compact hK.convex] at hv
  obtain ⟨hq,hM,heq⟩ := TD.gauge_law (by decide) (adm hs) hp hd hz hv (NK.vec (z 0))
  refine ⟨_,⟨hg,hq,hM.symm,?_⟩,heq⟩
  intro y hy
  have hl : level g y=shell K z (T s y) := by
    ext x
    rw [level,mem_setOf_eq]
    conv_lhs => rhs; rw [hG]
    exact TD.level_gauge hp hK h₀ hy
  rw [hl,level,hM,show {x | M g * Real.exp (-y)≤TD.gauge s (M g) (down K) (NK.vec (z 0)) x} =
    shell (down K) (NK.vec (z 0)) (T s y) from Set.ext (fun _ => TD.level_gauge hp hd hz hy)]
  exact compressed_shell hK (T_pos s hy) z

theorem Compression.dist (h : Compression s f p) (hs : 0<1+2*s) :
    FP.dist s p≤FP.dist s f := by
  refine FP.lower h.src (by decide) (adm hs) ?_
  intro g hg he
  obtain ⟨q,hq,hq'⟩ := compressed_gauge hs hg he
  exact (FP.upper hq.dst hq').trans (h.tv hq)

theorem Placed.press (h : Placed s u γ v f) (hs : 0<1+2*s) (hu : 0<u) (hg : 0≤γ) :
    ∃ p, Placed s u γ (NK.vec (v 0)) p ∧ FP.dist s p≤FP.dist s f := by
  have hv : NK.vec (v 0)∈LB.slice u 0 1 :=
    ⟨h.vertex.1,le_rfl,le_trans h.vertex.2.1 h.vertex.2.2⟩
  have hpl := tile_placed hs hu hv hg
  refine ⟨_,hpl,Compression.dist ?_ hs⟩
  refine ⟨h.law,hpl.law,(h.peak hs hu hg).trans (hpl.peak hs hu hg).symm,?_⟩
  intro y hy
  rw [h.levels _ hy,hpl.levels _ hy]
  exact compressed_tile .. 

end Planar.OK
