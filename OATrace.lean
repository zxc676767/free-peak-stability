import OALimit
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension NP NJ
variable {n : ℕ}

variable {A B C : ℕ → Set (Space 2)} {K : Set (Space 2)} {w : ℕ → Space 2}
  {δ : ℕ → ℝ} {z : Space 2} {W : Edge 2} {R D : ℝ}

variable {p : ℕ → ℕ} {u : Dual 2 → ℝ}

theorem Tracks.uniform (h : Tracks A B w δ p u) (hu : Continuous u)
    (S : Set (Dual 2)) (hS : IsCompact S) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ j in atTop, ∀ a ∈ S,
      |pairChange (A (p j)) (B (p j)) (w (p j)) (δ (p j)) a-u a|<ε := by
  by_contra ht
  rw [not_eventually] at ht
  obtain ⟨l,hl,hn⟩ := extraction_of_frequently_atTop ht
  push_neg at hn
  choose x hx he' using hn
  obtain ⟨y,_,k,hk,hy⟩ := hS.tendsto_subseq hx
  have hd := (h (l ∘ k) (hl.comp hk) _ _ hy).sub ((hu.tendsto _).comp hy)
  rw [sub_self] at hd
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hd ε he).exists
  rw [dist_zero_right,Real.norm_eq_abs] at hi
  exact not_lt_of_ge (he' (k i)) hi

theorem Tracks.trace (h : Tracks A B w δ p u) (hp : StrictMono p)
    (hC : ∀ j, PR.Solid (C j)) (hK : PR.Solid K)
    (hd : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0))
    (hz : z∈interior K) (hw : Observed A B C K w δ z W) :
    ∀ᵐ ω ∂σ 2, u (nu K z ω) = nu K z ω (W ω) := by
  obtain ⟨q,hq,ho⟩ := hw.subseq hp
  filter_upwards [moving hK hz hC hd,ho] with ω hm ht
  exact tendsto_nhds_unique (h q hq _ _ (hm.comp (hp.comp hq).tendsto_atTop)) ht

end Planar.OA
