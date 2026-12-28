import PEFit
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PE
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {s u v y : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap}
  {o b₀ : ℕ → Space 2} {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}

theorem samples (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j))
    {a : ℕ → Dual 2 → Space 2 → ℝ} {V₁ : Dual 2 → Space 2 → ℝ} (ha : Sweep a V₁)
    {l d : ℕ → ℝ} {ξ : ℕ → Space 2} {l₀ d₀ : ℝ} {x ξ₀ : Space 2}
    (hx : Tendsto (foot s u v F o b₀ z) atTop (𝓝 x))
    (hl₀ : Tendsto l atTop (𝓝 l₀)) (hd₀ : Tendsto d atTop (𝓝 d₀))
    (hξ : Tendsto ξ atTop (𝓝 ξ₀)) :
    let G := fun j => reference hk hz (hc j)
    let D := shape s u v F m (foot s u v F o b₀ z) G a
    Samples (testCost s u v F (apex s u v F m b₀ ξ) D l d)
      (fun y => ∫ ω, integrand hk hz s u v y U V₁ l₀ d₀ x ξ₀ ω ∂σ 2) := by
  intro G D k hk' Y y hy hY
  have hv := hk'.tendsto_atTop
  have hb : Sweep (a ∘ k) V₁ := ha.restrict hk'
  have ht : OC.Limit s u v (F ∘ k) (m ∘ k) (o ∘ k) (b₀ ∘ k) X₀ U := by
    obtain ⟨hf,hm,ha,hb,hδ,hK,hv',hg,hu,ht⟩ := hl
    exact ⟨hf.comp hv,fun i => hm _,fun i => ha _,fun i => hb _,fun i => hδ _,
      hK,hv',hg.comp hv,hu,fun i hi => ht (k ∘ i) (hk'.comp hi)⟩
  exact physical hs h ht hk hz (fun j => hc (k j)) hb (hx.comp hv)
    (hl₀.comp hv) (hd₀.comp hv) (hξ.comp hv) hy hY

theorem fitted (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j))
    {a : ℕ → Dual 2 → Space 2 → ℝ} {V₁ : Dual 2 → Space 2 → ℝ} (ha : Sweep a V₁)
    {x : Space 2} (hx : Tendsto (foot s u v F o b₀ z) atTop (𝓝 x))
    (hm : FlatMid s u v F m o)
    (ht : ∀ p : Dual 2, p x=supVal (prof hk hz).body p → leanAt s u v 0*U p≤V₁ p x)
    (r : ℝ) (ξ : Space 2) :
    let τ := clockShift s u v F r
    let l₀ := -((1+2*s)*r+variation (prof hk hz) V₁)/2
    Tendsto τ atTop (𝓝 0) ∧
    ∃ (P : ℕ → Space 2) (D : ℕ → Set (Space 2)) (l d : ℕ → ℝ),
      Tendsto l atTop (𝓝 l₀) ∧ Tendsto d atTop (𝓝 r) ∧
      (∀ᶠ j in atTop, ∃ g, Matches s u v F P D l d r j g) ∧
      Samples (testCost s u v F P D l d)
        (fun y => ∫ ω, integrand hk hz s u v y U V₁ l₀ r x ξ ω ∂σ 2) := by
  intro τ l₀
  let G := fun j => reference hk hz (hc j)
  let q := foot s u v F o b₀ z
  let b := repair G (OD.rate s F) q a
  let D := shape s u v F m q G b
  let S := fun j => slice (G j) (OD.rate s F j) (b j)
  let X := scalarCost s u v F r S
  let P := apex s u v F m b₀ (fun _ => ξ)
  have hd : ∀ j, 0<OD.rate s F j := hl.2.2.2.2.1
  have h₀ := ((error_limit 2 s).comp hl.1).sqrt
  rw [Real.sqrt_zero] at h₀
  have he := admissible hs h hl hk hz hc ha hx ht
  have hi := volume_rate hl hk hz hc he.1 hm
  have hu : First (OD.rate s F) X ((1+2*s)*r+variation (prof hk hz) V₁) :=
    scalar_rate hs h hl.1 hd r (S:=S) hi
  have hw := hu.limit hd h₀
  have hk' := (tendsto_const_nhds (x:=(1:ℝ))).div hw one_ne_zero
  have hr := hk'.sqrt
  rw [div_one,Real.sqrt_one] at hr
  obtain ⟨hτ,hbias⟩ := shift_limit hs h hl.1 hd r
  have hb := hr.mul hbias
  rw [one_mul] at hb
  have hl₀ : Tendsto (levelSlope (OD.rate s F) X) atTop (𝓝 l₀) :=
    square_rate (A:=X) (B:=fun _ => 1) hd h₀ tendsto_const_nhds hu
  refine ⟨hτ,P,D,levelSlope (OD.rate s F) X,levelBias s u v F r X,hl₀,hb,?_,?_⟩
  · filter_upwards [he.2,hw.eventually_const_lt zero_lt_one,hl.1.eventually (near_data 2 s)]
      with j hj hp hf
    exact matched hs r P (D:=D) (S:=S) hf.1 (hd j) hj.1 hj.2.1 hj.2.2 hp
  exact samples hs h hl hk hz hc he.1 hx hl₀ (d:=levelBias s u v F r X) hb tendsto_const_nhds

end Planar.PE
