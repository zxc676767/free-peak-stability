import LUNear
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LU
open Dimension ND
variable {n : ℕ} {A B C : Set (Space n)} {s u v t : ℝ}

open JS LV
open scoped NNReal RealInnerProductSpace

/-- Every vanishing positive deficit sequence admits a simultaneous
first variation for all smooth tests, with no geometric hypotheses. -/
theorem density_variation (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    {f : ℕ → Space n → ℝ} (hf : Tendsto f atTop (near n s)) :
    ∃ (R D : ℝ) (N : ℕ) (e : ℕ → Space n ≃L[ℝ] Space n) (z : ℕ → Space n),
      0<R ∧ 0<D ∧ (∀ j, good u v R D s (f (j+N)) (e j) (z j)) ∧
      let A := fun j => normalized (f (j+N)) u (e j) (z j)
      let B := fun j => normalized (f (j+N)) v (e j) (z j)
      let C := fun j => mix (A j) (B j) (1/2)
      let δ := fun j => Real.sqrt (V.errorV s (f (j+N)))
    ∃ (X Y : ℕ → Space n → Space n) (w : ℕ → Space n),
      let F := fun j => scaled (X j) (w j) (δ j)
      (∀ j, Transport (A j) (C j) (X j) (Y j)) ∧
      (∀ j, ∀ᵐ x, ∀ a b, ⟪fderiv ℝ (F j) x a,b⟫ = ⟪a,fderiv ℝ (F j) x b⟫) ∧
      Tendsto (fun j => ∫ x in C j, |LV.tr (fderiv ℝ (F j) x)|) atTop (𝓝 0) ∧
      (∀ j, Continuous (F j) ∧
        IntegrableOn (fun x => ‖F j x‖^2) (C j) ∧
        (∫ x in C j, ‖F j x‖^2) ≤ 24*(2*R*2^n)^2*D ∧
        IntegrableOn (fun x => ‖fderiv ℝ (F j) x‖^2) (C j) ∧
        (∫ x in C j, ‖fderiv ℝ (F j) x‖^2) ≤ 2*D) ∧
      (∀ (φ : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ) (L : ℝ≥0),
        (∀ x, HasFDerivAt φ (G x) x) → LipschitzWith L G →
        Tendsto (fun j => ((∫ x in A j, φ (x-w j)) - (∫ x in C j, φ x))/δ j -
          ∫ x in C j, G x (F j x)) atTop (𝓝 0)) := by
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
  have hd (j) : 0<δ j := Real.sqrt_pos.mpr (hp j).1
  have he (j) : volume.real (C j)-1 ≤ D*(δ j)^2 := (hp j).2
  obtain ⟨X,Y,w,hx,hb,hf'⟩ := first_variation (A:=A) (B:=B) (C:=C) hn hR
    (fun j => (hz j).2.1) (fun j => (hz j).2.2.1)
    (fun j => (hz j).2.2.2.1) (fun j => (hz j).2.2.2.2.1)
    (fun _ => rfl) (fun j => (hz j).2.2.2.2.2.1)
    (fun j => (hz j).2.2.2.2.2.2.1) hd ht he
  exact ⟨X,Y,w,hx,fun j => (hx j).symmetric _ _,divergence_tends w hx hd ht he,hb,hf'⟩

end Planar.LU
