import NJLimit
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LU
open Dimension ND
variable {n : ℕ} {A B C : Set (Space n)} {s u v t : ℝ}

open JS LV
open scoped NNReal RealInnerProductSpace

/-- Simultaneous compactness of the two normalized levels of a density,
the displacement, its derivatives and the full radial boundary traces. -/
theorem trace_compactness (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    {f : ℕ → Space n → ℝ} (hf : Tendsto f atTop (near n s)) :
    ∃ (R D : ℝ) (N : ℕ) (e : ℕ → Space n ≃L[ℝ] Space n) (z : ℕ → Space n),
      0<R ∧ 0<D ∧ (∀ j, good u v R D s (f (j+N)) (e j) (z j)) ∧
      let A := fun j => normalized (f (j+N)) u (e j) (z j)
      let B := fun j => normalized (f (j+N)) v (e j) (z j)
      let C := fun j => mix (A j) (B j) (1/2)
      let δ := fun j => Real.sqrt (V.errorV s (f (j+N)))
    ∃ (X Y : ℕ → Space n → Space n) (w : ℕ → Space n) (p : ℕ → ℕ)
      (V₀ : Velocity n) (T : Fields n) (K : Set (Space n)),
      let F := fun j => scaled (X j) (w j) (δ j)
      (∀ j, Transport (A j) (C j) (X j) (Y j)) ∧ StrictMono p ∧
      (∫ x, ‖V₀ x‖^2) ≤ 24*(2*R*2^n)^2*D ∧
      (∫ x, ‖T x‖^2) ≤ 2*D ∧
      (∀ᵐ x, deviator (T x)) ∧
      PR.Solid K ∧ K ⊆ closedBall 0 R ∧ volume.real K = 1 ∧
      Tendsto (fun j => hausdorffDist K (C (p j))) atTop (𝓝 0) ∧
      (∀ᵐ x, x ∉ K → V₀ x = 0) ∧ (∀ᵐ x, x ∉ K → T x = 0) ∧
      (∀ (φ : Space n → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ interior K → ∀ (i : Fin n) (a : Space n),
        (∫ x, ⟪T x i,a⟫*φ x) =
          -(∫ x, ⟪V₀ x,a⟫*fderiv ℝ φ x (EuclideanSpace.basisFun (Fin n) ℝ i))) ∧
      (∀ (ψ : Space n → ℝ), ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ interior K → ∀ k : Fin n,
        let b := EuclideanSpace.basisFun (Fin n) ℝ
        (∑ i, ∫ x, ⟪V₀ x,b k⟫ * fderiv ℝ (fderiv ℝ ψ) x (b i) (b i)) = 0) ∧
      (∀ (ψ : Space n → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ interior K → (∫ x in K, fderiv ℝ ψ x (V₀ x)) = 0) ∧
      (∀ z : Velocity n, Tendsto (fun j =>
        ∫ x in C (p j), ⟪F (p j) x,z x⟫)
        atTop (𝓝 (∫ x, ⟪V₀ x,z x⟫))) ∧
      (∀ Z : Fields n, Tendsto (fun j =>
        ∫ x in C (p j), ⟪cols (fderiv ℝ (F (p j)) x), Z x⟫)
        atTop (𝓝 (∫ x, ⟪T x,Z x⟫))) ∧
      (∀ (φ : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ) (L : ℝ≥0),
        (∀ x, HasFDerivAt φ (G x) x) → LipschitzWith L G →
        Tendsto (fun j => ((∫ x in A (p j), φ (x-w (p j))) -
          (∫ x in C (p j), φ x))/δ (p j))
          atTop (𝓝 (∫ x in K, G x (V₀ x)))) ∧
      (∀ S : Set (Space n), IsCompact S → S.Nonempty → S ⊆ interior K →
        Tendsto (fun j => ∫ x in S, ‖F (p j) x-V₀ x‖^2) atTop (𝓝 0)) ∧
      (∀ z₀ ∈ interior K, ∃ W : NJ.Edge n, NJ.IsTrace K z₀ V₀ W ∧
        Tendsto (fun j =>
          ∫ ω, ‖NJ.trace (F (p j)) (C (p j)) z₀ ω-W ω‖^2 ∂NJ.σ n)
          atTop (𝓝 0)) := by
  obtain ⟨R,D,N,e,z,hR,hD,hz,X,Y,w,p,V₀,T,K,hx,hp,hv,hT,hsym,hK,hb,hk,hd,
    ho₁,ho₂,hw,hh,hf',hv',hT',hd'⟩ := harmonic_limit hn hs h hf
  refine ⟨R,D,N,e,z,hR,hD,hz,?_⟩
  intro A B C δ
  have hδ (j) : 0 < δ j := Real.sqrt_pos.mpr (hz j).2.2.2.2.2.2.2.1
  have he (j) : volume.real (C j)-1 ≤ D*(δ j)^2 := (hz j).2.2.2.2.2.2.2.2
  have hF := NJ.transport_family (A:=A ∘ p) (U:=C ∘ p) (X:=X ∘ p)
    (Y:=Y ∘ p) (δ:=δ ∘ p) (V:=V₀)
    (fun j => hx (p j)) (w ∘ p) (fun j => hδ (p j)) hD (fun j => he (p j)) hK hd hv'
  letI : NeZero n := ⟨hn.ne'⟩
  exact ⟨X,Y,w,p,V₀,T,K,hx,hp,hv,hT,hsym,hK,hb,hk,hd,
    ho₁,ho₂,hw,hh,hf',hv',hT',hd',fun _ => hF.local_limit,fun _ => hF.strong⟩

end Planar.LU

