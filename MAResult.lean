import MAVelocity

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}

open LJ
variable {S : Base n} {K : ℝ≥0} {F : Space n → Space n}
  {u w : Space n} {R D P : ℝ}

variable {φ : Space n → ℝ} {G : Space n → Space n →L[ℝ] ℝ}
    {L : ℝ≥0} {M : ℝ}


/-- Simultaneous first-variation compactness for bounded midpoint bodies.
T and v are weak limits after extension by zero, on the whole ambient space.
The sharp spectral coefficient survives passage to the weak limit. -/
theorem compact_first_variation (hn : 0<n) (hR : 0<R)
    {A B C : ℕ → Set (Space n)} {δ : ℕ → ℝ}
    (ha : ∀ j, PR.Solid (A j)) (hb : ∀ j, PR.Solid (B j))
    (hA : ∀ j, volume.real (A j)=1) (hB : ∀ j, volume.real (B j)=1)
    (hm : ∀ j, C j = JS.mix (A j) (B j) (1/2))
    (hc : ∀ j, C j ⊆ closedBall 0 R) (hv' : ∀ j, volume.real (C j) ≤ 2)
    (hδ : ∀ j, 0 < δ j) (ht : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2) :
    ∃ (X Y : ℕ → Space n → Space n) (w : ℕ → Space n) (p : ℕ → ℕ)
      (v : Velocity n) (T : Fields n),
      let F := fun j => scaled (X j) (w j) (δ j)
      (∀ j, Transport (A j) (C j) (X j) (Y j)) ∧ StrictMono p ∧
      (∫ x, ‖v x‖^2) ≤ 24*(2*R*2^n)^2*D ∧
      (∫ x, ‖T x‖^2) ≤ 2*D ∧
      (∀ z : Velocity n, Tendsto (fun j =>
        ∫ x in C (p j), ⟪F (p j) x,z x⟫)
        atTop (𝓝 (∫ x, ⟪v x,z x⟫))) ∧
      (∀ Z : Fields n, Tendsto (fun j =>
        ∫ x in C (p j), ⟪cols (fderiv ℝ (F (p j)) x), Z x⟫)
        atTop (𝓝 (∫ x, ⟪T x,Z x⟫))) ∧
      (∀ (φ : Space n → ℝ) (G : Space n → Space n →L[ℝ] ℝ) (L : ℝ≥0),
        (∀ x, HasFDerivAt φ (G x) x) → LipschitzWith L G →
        Tendsto (fun j => ((∫ x in A (p j), φ (x-w (p j))) -
          (∫ x in C (p j), φ x))/δ (p j))
          atTop (𝓝 (∫ x in closedBall 0 R, G x (v x)))) := by
  obtain ⟨X,Y,w,h,hs,hd⟩ := first_variation hn hR ha hb hA hB hm hc hv' hδ ht he
  let F := fun j => scaled (X j) (w j) (δ j)
  obtain ⟨q,T,hq,hT,hZ⟩ := weak_limit w h hδ ht he
  obtain ⟨r,v,hr,he',hz⟩ := velocity_limit (C:=C ∘ q) (F:=F ∘ q)
    (fun j => (h (q j)).c.compact) (fun j => (hs (q j)).1) (fun j => (hs (q j)).2.2.1)
  let p := q ∘ r
  have hp : StrictMono p := hq.comp hr
  refine ⟨X,Y,w,p,v,T,h,hp,he',hT,hz,fun Z => (hZ Z).comp hr.tendsto_atTop,?_⟩
  intro φ G L hd' hl
  have hv := test_velocity (C:=C) (F:=F) (p:=p) (v:=v)
    (fun j => (h j).c.compact.measurableSet) hc hz hl.continuous
  have hu := ((hd φ G L hd' hl).comp hp.tendsto_atTop).add hv
  simp only [Function.comp_apply,zero_add,F,sub_add_cancel] at hu
  exact hu

end Planar.LV

