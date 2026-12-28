import OATrace
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension NP NJ
variable {n : ℕ}

open JS LV LU ND
variable {s u v : ℝ}

/-- On a single subsequence of any planar near-extremizing sequence the
centered support velocity converges uniformly on every compact set of
covectors. Its limit identifies the normal component in every radial chart. -/
theorem planar (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    {f : ℕ → Space 2 → ℝ} (hf : Tendsto f atTop (near 2 s)) :
    ∃ (R D : ℝ) (N : ℕ) (e : ℕ → Space 2 ≃L[ℝ] Space 2) (z : ℕ → Space 2),
      0<R ∧ 0<D ∧ (∀ j, good u v R D s (f (j+N)) (e j) (z j)) ∧
      let A := fun j => normalized (f (j+N)) u (e j) (z j)
      let B := fun j => normalized (f (j+N)) v (e j) (z j)
      let C := fun j => mix (A j) (B j) (1/2)
      let δ := fun j => Real.sqrt (V.errorV s (f (j+N)))
    ∃ (w : ℕ → Space 2) (p : ℕ → ℕ) (V₀ : Velocity 2) (K : Set (Space 2))
      (U : Dual 2 → ℝ), StrictMono p ∧
      PR.Solid K ∧ K ⊆ closedBall 0 R ∧ volume.real K = 1 ∧
      Tendsto (fun j => hausdorffDist K (C (p j))) atTop (𝓝 0) ∧
      Continuous U ∧ Tracks A B w δ p U ∧
      (∀ S : Set (Dual 2), IsCompact S → ∀ ε : ℝ, 0<ε →
        ∀ᶠ j in atTop, ∀ a ∈ S,
          |pairChange (A (p j)) (B (p j)) (w (p j)) (δ (p j)) a-U a| < ε) ∧
      ∀ z₀ ∈ interior K, ∃ W : Edge 2, IsTrace K z₀ V₀ W ∧
        (∀ᵐ ω ∂σ 2, U (nu K z₀ ω)=nu K z₀ ω (W ω)) := by
  obtain ⟨R,D,N,e,z,hR,hD,hg,X,Y,w,p,V₀,T,K,hx,hp,_,_,_,hK,hb,hv,hd,
    _,_,_,_,_,_,_,_,_,ht⟩ := LU.support_compactness (by norm_num) hs h hf
  refine ⟨R,D,N,e,z,hR,hD,hg,?_⟩
  intro A B C δ
  have h₀ (j) : Bound R D (A j) (B j) (δ j) := by
    obtain ⟨_,ha,hb,ha',hb',hc,hu,hg',hl⟩ := hg j
    exact ⟨ha,hb,ha',hb',hc,hu,Real.sqrt_pos.mpr hg',hl⟩
  have ho (x) (hxi : x∈interior K) :
      ∃ W, IsTrace K x V₀ W ∧ Observed (A ∘ p) (B ∘ p) (C ∘ p) K (w ∘ p) (δ ∘ p) x W := by
    obtain ⟨W,hw,_,hi,_,ht'⟩ := ht x hxi
    refine ⟨W,hw,?_,ht'⟩
    filter_upwards [hi] with j hj
    simp only [Function.comp_apply]
    rw [pair_error_eq (A:=A (p j)) (B:=B (p j)) (C:=C (p j))
      (hx (p j)).a (h₀ (p j)).2.1 (hx (p j)).c rfl]
    exact hj
  obtain ⟨x,hxi⟩ := hK.interior_nonempty
  obtain ⟨W,_,hw⟩ := ho x hxi
  obtain ⟨q,U,hq,hU,hu⟩ := extract hD (fun j => h₀ (p j)) (fun j => (hx (p j)).c)
    hK hd hxi hw
  refine ⟨w,p ∘ q,V₀,K,U,hp.comp hq,hK,hb,hv,hd.comp hq.tendsto_atTop,hU,hu,hu.uniform hU,?_⟩
  intro y hy
  obtain ⟨W,h₁,h₂⟩ := ho y hy
  exact ⟨W,h₁,hu.trace hq (fun j => (hx (p j)).c) hK hd hy h₂⟩

end Planar.OA
