import ZZSlice
import ZZPoly
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZZ
open Dimension ND Ref BP BL HG HI XT
variable {n : ℕ} {s u v a b r y d k : ℝ} {f g : Space n → ℝ}


variable {e : ℕ → ℝ → ℝ} {W : ℝ → ℝ}

theorem select_ae (hw : Integrable W) (hi : ∀ᶠ j in atTop, Integrable (e j))
    (ht : Tendsto (fun j => ∫ y, |e j y-W y|) atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ᵐ y ∂volume, Tendsto (fun j => e (p j) y) atTop (𝓝 (W y)) := by
  obtain ⟨p,hp,h⟩ := OA.ae_extract (f:=fun j y => |e j y-W y|) (fun _ _ => abs_nonneg _)
    (hi.mono fun _ hj => (hj.sub hw).abs) ht
  refine ⟨p,hp,?_⟩
  filter_upwards [h] with y hy
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq] using hy

theorem side {P : ℝ → Prop} (h : ∀ᵐ y ∂volume, P y) (hu : u<v) :
    ∃ y∈Ioo u v, P y := by
  by_contra! hh
  have hv : volume (Ioo u v)=0 := measure_mono_null
    (show Ioo u v ⊆ {y | ¬ P y} from fun x hx => hh x hx) (ae_iff.mp h)
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hv
  exact (not_le.mpr (sub_pos.mpr hu)) hv

variable {f₁ g₁ : ℕ → Space n → ℝ} {D c : ℕ → ℝ}

theorem encode (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hg : ∀ᶠ j in atTop, Law s (f₁ j) ∧ Law s (g₁ j) ∧ BL.mean (g₁ j)=Center.mu n s) :
    ∃ a b : ℕ → ℝ, ∀ᶠ j in atTop, ∀ y,
      volume.real (slice (g₁ j) (M (f₁ j)) y)=(max (a j*T s y+b j) 0)^n := by
  have h (j : ℕ) : ∃ a b : ℝ, (Law s (f₁ j) ∧ Law s (g₁ j) ∧ BL.mean (g₁ j)=Center.mu n s) →
      ∀ y, volume.real (slice (g₁ j) (M (f₁ j)) y)=(max (a*T s y+b) 0)^n := by
    by_cases hj : Law s (f₁ j) ∧ Law s (g₁ j) ∧ BL.mean (g₁ j)=Center.mu n s
    · obtain ⟨a,b,hb⟩ := affine_vol hn hs hj.1.M_eq.1 hj.2.1 hj.2.2
      exact ⟨a,b,fun _ => hb⟩
    exact ⟨0,0,fun h => (hj h).elim⟩
  choose a b h' using h
  exact ⟨a,b,hg.mono fun j hj => h' j hj⟩

end Planar.ZZ
