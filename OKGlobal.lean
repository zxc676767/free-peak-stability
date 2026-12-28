import OKControl

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {F L : ℝ → ℝ} {D H : ℝ}
open LB.Patch

def LocalTest (s c a D u γ : ℝ) : Prop :=
  ∀ (η : ℝ) (z : E) (F : Set E), Bounded u (rateC u D) η z → PR.Solid F → 0∈F →
    Integrable (Function.uncurry (loss s c u γ η z F)) (LB.pos.prod volume) →
    a ≤ ∫ t, (∫ x, loss s c u γ η z F t x) ∂LB.pos

theorem near_prices (hs : 0<1+2*s) (hq : QData s F L) (hc : c∈Ioo (-1:ℝ) 1)
    (hu : 0<u) (hH : 0<H) (h₁ : H<F (-c)) (h₂ : u*H<F c) (h₃ : u^2*H<L (-c)) :
    ∀ᶠ v in 𝓝 u, Prices s c v H := by
  letI := ν_prob hs
  obtain ⟨⟨_,hf⟩,⟨_,hl⟩⟩ := hq
  have hp := HP.quantile_pos hf hc
  filter_upwards [eventually_gt_nhds hu,
    (show ContinuousAt (fun v => v*H) u by fun_prop).eventually (eventually_lt_nhds h₂),
    (show ContinuousAt (fun v => v^2*H) u by fun_prop).eventually
      (eventually_lt_nhds h₃)] with v hv h₂ h₃
  exact ⟨ordinary_price hs hf (Ioo_subset_Icc_self hc) (neg_le_neg h₁.le)
    ((neg_nonpos.mpr hH.le).trans hp.le),
    ordinary_price hs hf (Ioo_subset_Icc_self hc)
      ((neg_nonpos.mpr (hH.trans h₁).le).trans (mul_pos hv hH).le) h₂.le,
    LB.wall_price hs hf hl hc (neg_le_neg h₃.le)
      ((neg_nonpos.mpr (mul_pos (sq_pos_of_pos hv) hH).le).trans hp.le)⟩

theorem joint_global (hs : 0<1+2*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hu : 0<u) (hH : 0<H) (hD : 0<D) (ha : a<u*H)
    (hP : ∀ᶠ v in 𝓝 u, Prices s c v H) :
    ∀ᶠ q in 𝓝 (u,(0:ℝ)), 0<q.2 → LocalTest s c a D q.1 q.2 := by
  letI : SFinite LB.pos := by unfold LB.pos JW.pos;infer_instance
  let B := fun v => rateC v D
  let K := fun v => cushion v H (B v)
  have hB := rateC_pos u hD
  have hk : 0<K u := by unfold K B cushion;positivity
  let δ := min (min (1/4) (u/4)) ((u*H-a)/(2*K u))
  have hδ : 0<δ := by have := sub_pos.mpr ha;unfold δ;positivity
  have hδ' : δ ≤ min (1/4) (u/4) := min_le_left _ _
  have hδ₁ : 3*δ≤1 := by linarith only [hδ'.trans (min_le_left _ _)]
  have hδ₂ : 3*δ<u := by linarith only [hu,hδ'.trans (min_le_right _ _)]
  have hδ₃ : a < u*H-δ*K u := by
    have h := (le_div_iff₀ (by positivity : 0<2*K u)).mp
      (show δ ≤ (u*H-a)/(2*K u) from min_le_right _ _)
    linarith only [h,ha]
  let f := fun q : ℝ×ℝ => q.1*H-δ*K q.1-(3+q.1)*tax s (B q.1) (LB.Patch.width q.1 δ) q.2
  have hf : ContinuousAt f (u,0) := by
    unfold f tax err LB.Patch.scale LB.Patch.width K B cushion rateC
    fun_prop (disch:=positivity)
  have h₀ : a<f (u,0) := by simpa [f,tax,err] using hδ₃
  filter_upwards [hf.eventually (eventually_gt_nhds h₀),
    continuousAt_fst.eventually hP,continuousAt_fst.eventually (eventually_gt_nhds hδ₂),
    continuousAt_snd.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))] with q hq hp hx hy
  intro hg η z F M hF h₀ hi
  have hL := fine hδ hδ₁ hx.le
  have hB' := rateC_pos q.1 hD
  have hh := hL.pos
  have hj := J1_pos hs
  have ht : 0≤tax s (rateC q.1 D) (LB.Patch.width q.1 δ) q.2 := by
    unfold tax err LB.Patch.scale;positivity
  have h₁ := uniform_score M (lt_trans (by positivity) hx) hH hδ ht
  have hi' : Integrable (Patch.profile s c q.1 q.2 η z F) := hi.integral_prod_right
  have hm := (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
  exact (hq.le.trans h₁).trans ((Patch.total hF h₀ hs hg hy.le
    (Ioo_subset_Icc_self hc) M hB' hp hL hi').trans_eq hm)

end Planar.OK
