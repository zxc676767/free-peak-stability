import OPGet
import OPDensity
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LU
open Dimension ND
variable {n : ℕ} {A B C : Set (Space n)} {s u v t : ℝ}

open JS LV
open scoped NNReal RealInnerProductSpace

set_option maxHeartbeats 1500000 in
/-- Simultaneous compactness of the two normalized levels of a density,
the displacement, its derivatives and the full radial boundary traces.
At moving supporting normals the normalized support difference of
the first translated body and the midpoint body converges in L¹
to the normal displacement. Equivalently the centered two-level
support difference divided by twice the scale has the same limit.
The latter limit is a measurable function of the limiting normal
in each chart even for a nonsmooth limiting body. The translated
endpoints converge to the same limiting body. Their normal difference
converges strongly in L² and the radial loss is quadratic. -/
theorem aligned_compactness (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    {f : ℕ → Space n → ℝ} (hf : Tendsto f atTop (near n s)) :
    ∃ (R D : ℝ) (N : ℕ) (e : ℕ → Space n ≃L[ℝ] Space n) (z : ℕ → Space n),
      0<R ∧ 0<D ∧ (∀ j, good u v R D s (f (j+N)) (e j) (z j)) ∧
      let A := fun j => normalized (f (j+N)) u (e j) (z j)
      let B := fun j => normalized (f (j+N)) v (e j) (z j)
      let C := fun j => mix (A j) (B j) (1/2)
      let δ := fun j => Real.sqrt (V.errorV s (f (j+N)))
    ∃ (X Y : ℕ → Space n → Space n) (w : ℕ → Space n) (p : ℕ → ℕ)
      (V₀ : Velocity n) (T : Fields n) (K : Set (Space n)),
      let F := fun j => LV.scaled (X j) (w j) (δ j)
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
      (∀ z₀ ∈ interior K, ∃ W : NJ.Edge n, NJ.IsTrace K z₀ V₀ W ∧ OP.Factored K z₀ W ∧
        OP.Aligned (NJ.center K z₀)
          (fun j => OP.move (B (p j)) (-w (p j)) z₀)
          (fun j => OP.move (A (p j)) (w (p j)) z₀)
          (fun j => NJ.center (C (p j)) z₀)
          (δ ∘ p) (OP.component K z₀ W) ∧
        Tendsto (fun j =>
          ∫ ω, ‖NJ.trace (F (p j)) (C (p j)) z₀ ω-W ω‖^2 ∂NJ.σ n)
          atTop (𝓝 0) ∧
        (∀ᶠ j in atTop, Integrable
          (NP.supportError (A (p j)) (C (p j)) K (w (p j)) z₀ (δ (p j)) W) (NJ.σ n)) ∧
        Tendsto (fun j =>
          ∫ ω, NP.supportError (A (p j)) (C (p j)) K (w (p j)) z₀ (δ (p j)) W ω ∂NJ.σ n)
          atTop (𝓝 0) ∧
        Tendsto (fun j =>
          ∫ ω, NP.pairError (A (p j)) (B (p j)) (C (p j)) K (w (p j)) z₀ (δ (p j)) W ω ∂NJ.σ n)
          atTop (𝓝 0)) := by
  obtain ⟨R,hR,D,hD,hg⟩ := normalized_near hn hs h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually hg)
  choose e z hz using fun j => hN (j+N) (Nat.le_add_left N j)
  refine ⟨R,D,N,e,z,hR,hD,hz,?_⟩
  intro A B C δ
  have ht : Tendsto δ atTop (𝓝 0) := by
    have hs' := ((error_limit n s).comp hf).sqrt
    rw [Real.sqrt_zero] at hs'
    exact hs'.comp (tendsto_add_atTop_nat N)
  have hp (j) := (hz j).2.2.2.2.2.2.2
  have hd₁ (j) : 0<δ j := Real.sqrt_pos.mpr (hp j).1
  have he (j) : volume.real (C j)-1 ≤ D*(δ j)^2 := (hp j).2
  obtain ⟨X,Y,w,p,V₀,T,hx,hg',hp',hv,hT,hv',hT',hd'⟩ := tight_first_variation (A:=A) (B:=B) (C:=C) hn hR
    (fun j => (hz j).2.1) (fun j => (hz j).2.2.1)
    (fun j => (hz j).2.2.2.1) (fun j => (hz j).2.2.2.2.1)
    (fun _ => rfl) (fun j => (hz j).2.2.2.2.2.1)
    (fun j => (hz j).2.2.2.2.2.2.1) hd₁ ht he
  have hsym := MatrixLimit.transport (C:=C ∘ p) (X:=X ∘ p) (Y:=Y ∘ p) (δ:=δ ∘ p) (B:=A ∘ p)
    (w ∘ p) (fun j => hx (p j)) (fun j => hd₁ (p j)) (ht.comp hp'.tendsto_atTop)
    (fun j => he (p j)) hT'

  let F := fun j => LV.scaled (X j) (w j) (δ j)
  have hh (j) : C j ⊆ closedBall 0 R := (hz j).2.2.2.2.2.1
  have hvol : Tendsto (fun j => volume.real (C j)) atTop (𝓝 1) := by
    have hl (j) : 1 ≤ volume.real (C j) := mix_lb hn (hz j).2.1 (hz j).2.2.1
      (hz j).2.2.2.1 (hz j).2.2.2.2.1 (by norm_num)
    have hu (j) : volume.real (C j) ≤ D*(δ j)^2 + 1 := sub_le_iff_le_add.mp (hz j).2.2.2.2.2.2.2.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hl hu
    simpa using ((ht.pow 2).const_mul D).add_const 1
  obtain ⟨q,K,hq,hK,hb,hk,hd,_,ho⟩ := MD.compactness (C:=C ∘ p)
    (fun j => (hx (p j)).c) (fun j => hh (p j)) (hvol.comp hp'.tendsto_atTop)
  have hv'' (u : Velocity n) := (hv' u).comp hq.tendsto_atTop
  have hT'' (Z : Fields n) := (hT' Z).comp hq.tendsto_atTop
  have ho₁ := support_limit (f:=F ∘ (p ∘ q)) (V:=V₀) hK.compact ho hv''
  have ho₂ := support_limit (f:=fun j x => cols (fderiv ℝ (F (p (q j))) x))
    (V:=T) hK.compact ho hT''
  have hw (φ : Space n → ℝ) := interior_derivative (φ:=φ) (C:=C) (p:=p ∘ q) (w:=w) (δ:=δ)
    (v:=V₀) (T:=T) hx hK.compact hK.nonempty hd hv'' hT''
  refine ⟨X,Y,w,p ∘ q,V₀,T,K,hx,hp'.comp hq,hv,hT,hsym,hK,hb,hk,hd,ho₁,ho₂,hw,
    fun _ => weak_harmonic hsym hw,fun _ => interior_flux hsym hw,hv'',hT'',?_,?_⟩
  · intro φ G L hφ hl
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
  let l := p ∘ q
  have hF := NJ.transport_family (A:=A ∘ l) (U:=C ∘ l) (X:=X ∘ l)
    (Y:=Y ∘ l) (δ:=δ ∘ l) (V:=V₀)
    (fun j => hx (l j)) (w ∘ l) (fun j => hd₁ (l j)) hD (fun j => he (l j)) hK hd hv''
  letI : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun _ => hF.local_limit,?_⟩
  intro z₀ hz₀
  obtain ⟨W,hw₀,hw₁,hw₂,hw₃⟩ := NP.support_trace (A:=A ∘ l) (B:=B ∘ l)
    (C:=C ∘ l) (X:=X ∘ l) (Y:=Y ∘ l) (δ:=δ ∘ l) (w:=w ∘ l)
    (fun j => hx (l j)) (fun j => hg' (l j)) (fun _ => rfl)
    hR (fun j => hh (l j)) (fun j => hd₁ (l j)) (ht.comp (hp'.comp hq).tendsto_atTop)
    (fun j => he (l j)) hF hz₀
  have hfac := OP.factor_trace (A:=A ∘ l) (B:=B ∘ l) (C:=C ∘ l)
    (X:=X ∘ l) (Y:=Y ∘ l) (δ:=δ ∘ l) (w:=w ∘ l) hn (fun j => hx (l j))
    (fun j => hg' (l j)) (fun _ => rfl) (fun j => (hz (l j)).2.2.1)
    (fun j => (hz (l j)).2.2.2.2.1) hR (fun j => hh (l j)) (fun j => hd₁ (l j))
    (ht.comp (hp'.comp hq).tendsto_atTop) (fun j => he (l j)) hF hb hz₀ hw₁ hw₃
  have halign := OP.align_trace (A:=A ∘ l) (B:=B ∘ l) (C:=C ∘ l)
    (X:=X ∘ l) (Y:=Y ∘ l) (δ:=δ ∘ l) (w:=w ∘ l) hn (fun j => hx (l j))
    (fun j => hg' (l j)) (fun _ => rfl) (fun j => (hz (l j)).2.2.1)
    (fun j => (hz (l j)).2.2.2.2.1) hR (fun j => hh (l j)) (fun j => hd₁ (l j))
    (ht.comp (hp'.comp hq).tendsto_atTop) (fun j => he (l j)) hF hD hk hz₀ hw₁
  refine ⟨W,hw₀,hfac,halign,hw₁,hw₂,hw₃,hw₃.congr' (Eventually.of_forall fun j => ?_)⟩
  exact congrArg (fun F : NJ.Dir n → ℝ => ∫ ω, F ω ∂NJ.σ n)
    (NP.pair_error_eq (hx (l j)).a (hz (l j)).2.2.1 (hx (l j)).c rfl K
      (w (l j)) z₀ (δ (l j)) W).symm

end Planar.LU
