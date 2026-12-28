import MBResult
import MBOutside
import MCResult
import MDResult
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LU
open Dimension ND
variable {n : ℕ} {A B C : Set (Space n)} {s u v t : ℝ}

open JS LV
open scoped NNReal RealInnerProductSpace

/-- Simultaneous compactness of the two normalized levels of a density,
the displacement and its derivatives. -/
theorem interior_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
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
          atTop (𝓝 (∫ x in K, G x (V₀ x)))) := by
  obtain ⟨R,D,N,e,z,hR,hD,hz,X,Y,w,p,V₀,T,hx,hp,hv,hT,hsym,hv',hT',hd'⟩ :=
    density_compact hn hs h hf
  refine ⟨R,D,N,e,z,hR,hD,hz,?_⟩
  intro A B C δ
  let F := fun j => scaled (X j) (w j) (δ j)
  have ht : Tendsto δ atTop (𝓝 0) := by
    have hs' := ((error_limit n s).comp hf).sqrt
    rw [Real.sqrt_zero] at hs'
    exact hs'.comp (tendsto_add_atTop_nat N)
  have hh (j) : C j ⊆ closedBall 0 R := (hz j).2.2.2.2.2.1
  have hvol : Tendsto (fun j => volume.real (C j)) atTop (𝓝 1) := by
    have hl (j) : 1 ≤ volume.real (C j) := mix_lb hn (hz j).2.1 (hz j).2.2.1
      (hz j).2.2.2.1 (hz j).2.2.2.2.1 (by norm_num)
    have hu (j) : volume.real (C j) ≤ D*(δ j)^2 + 1 := sub_le_iff_le_add.mp (hz j).2.2.2.2.2.2.2.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hl hu
    simpa using ((ht.pow 2).const_mul D).add_const 1
  obtain ⟨q,K,hq,hK,hb,hk,hd,_,ho⟩ := MD.compactness (C:=C ∘ p)
    (fun j => (hx (p j)).c) (fun j => hh (p j)) (hvol.comp hp.tendsto_atTop)
  have hv'' (u : Velocity n) := (hv' u).comp hq.tendsto_atTop
  have hT'' (Z : Fields n) := (hT' Z).comp hq.tendsto_atTop
  have ho₁ := support_limit (f:=F ∘ (p ∘ q)) (V:=V₀) hK.compact ho hv''
  have ho₂ := support_limit (f:=fun j x => cols (fderiv ℝ (F (p (q j))) x))
    (V:=T) hK.compact ho hT''
  refine ⟨X,Y,w,p ∘ q,V₀,T,K,hx,hp.comp hq,hv,hT,hsym,hK,hb,hk,hd,ho₁,ho₂,?_,hv'',hT'',?_⟩
  · exact fun φ hφ hc hi => interior_derivative (C:=C) (p:=p ∘ q) (w:=w) (δ:=δ)
      (v:=V₀) (T:=T) hx hK.compact hK.nonempty hd hv'' hT'' hφ hc hi
  intro φ G L hφ hl
  have he : (∫ x in K, G x (V₀ x)) = ∫ x in closedBall 0 R, G x (V₀ x) := by
    rw [← integral_indicator hK.compact.measurableSet,← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards [ho₁] with x hx'
    by_cases hy : x ∈ K
    · rw [indicator_of_mem hy,indicator_of_mem (hb hy)]
    by_cases hz' : x ∈ closedBall 0 R
    · rw [indicator_of_not_mem hy,indicator_of_mem hz',hx' hy,map_zero]
    rw [indicator_of_not_mem hy,indicator_of_not_mem hz']
  rw [he]
  exact (hd' φ G L hφ hl).comp hq.tendsto_atTop

end Planar.LU
