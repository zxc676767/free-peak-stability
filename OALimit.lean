import OACoords
import OACompact
import OARecover
import OAObserve
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension NP NJ
variable {n : ℕ}

variable {A B C : ℕ → Set (Space 2)} {K : Set (Space 2)} {w : ℕ → Space 2}
  {δ : ℕ → ℝ} {z : Space 2} {W : Edge 2} {R D : ℝ}

def Tracks (A B : ℕ → Set (Space 2)) (w : ℕ → Space 2) (δ : ℕ → ℝ)
    (p : ℕ → ℕ) (u : Dual 2 → ℝ) :=
  ∀ (l : ℕ → ℕ), StrictMono l → ∀ (x : ℕ → Dual 2) (y : Dual 2),
    Tendsto x atTop (𝓝 y) →
    Tendsto (fun j => let i := p (l j); pairChange (A i) (B i) (w i) (δ i) (x j))
      atTop (𝓝 (u y))

theorem extract (hD : 0<D) (h : ∀ j, Bound R D (A j) (B j) (δ j))
    (hC : ∀ j, PR.Solid (C j))
    (hK : PR.Solid K) (hd : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0))
    (hz : z∈interior K) (hw : Observed A B C K w δ z W) :
    ∃ (p : ℕ → ℕ) (u : Dual 2 → ℝ), StrictMono p ∧ Continuous u ∧ Tracks A B w δ p u := by
  obtain ⟨e,he⟩ := KL.Plane.coordinates₂
  obtain ⟨M,hm,hr⟩ := regular he hD R
  obtain ⟨φ,f,hφ,hf,_,ht⟩ := compact (f:=fun j => residual e (A j) (B j) (δ j))
    hm (fun j => hr _ _ _ (h j))
  obtain ⟨q,hq,ho⟩ := hw.subseq hφ
  let b := φ ∘ q
  have hb : StrictMono b := hφ.comp hq
  let v (j) := drift e (A (b j)) (B (b j)) (w (b j)) (δ (b j))
  let U (j) := nu (C (b j)) z
  have hu : ∀ᵐ ω ∂σ 2, Tendsto (fun j => U j ω) atTop (𝓝 (nu K z ω)) :=
    (moving hK hz hC hd).mono (fun _ h => h.comp hb.tendsto_atTop)
  have hv : ∀ᵐ ω ∂σ 2, Tendsto (fun j => U j ω (v j)) atTop
      (𝓝 (nu K z ω (W ω) - f (point e (nu K z ω)))) := by
    filter_upwards [ho,hu] with ω h₁ h₂
    have hs := ht q hq _ _ (((point_cont e).tendsto _).comp h₂)
    refine (h₁.sub hs).congr' (Eventually.of_forall fun j => ?_)
    simp only [Function.comp_apply,b,v,U,split_change e,add_sub_cancel_left]
  obtain ⟨r,x,hr,hx⟩ := compact_shift (U:=U) (v:=v) (by norm_num) hK hz hu hv
  refine ⟨b ∘ r,fun p => f (point e p)+p x,hb.comp hr,?_,?_⟩
  · exact (hf.comp (point_cont e)).add (continuous_id.clm_apply continuous_const)
  intro l hl y a hy
  have hm := ht (q ∘ r ∘ l) (hq.comp (hr.comp hl)) _ _
    (((point_cont e).tendsto _).comp hy)
  have hc := apply_limit hy (hx.comp hl.tendsto_atTop)
  refine (hm.add hc).congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply,b,v,split_change e]

end Planar.OA
