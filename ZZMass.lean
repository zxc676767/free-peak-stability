import ZZForce
import ZZIntegral
import ZZSlice
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZZ
open Dimension ND Ref BP BL HG HI XT
variable {n : ℕ} {s u v a b r y d k : ℝ} {f g : Space n → ℝ}


variable {f₁ g₁ : ℕ → Space n → ℝ} {D c l : ℕ → ℝ} {B C : ℝ} {W : ℝ → ℝ}


theorem flatten (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hD : ∀ j,0<D j)
    (hg : ∀ᶠ j in atTop, Law s (f₁ j) ∧ Law s (g₁ j) ∧ BL.mean (g₁ j)=Center.mu n s)
    (ha : ∀ᵐ y ∂volume, Tendsto (fun j => XU.density (f₁ j) (g₁ j) (D j) y)
      atTop (𝓝 (XT.profile n s B y)))
    (he : Tendsto (fun j => ∫ y, XU.density (f₁ j) (g₁ j) (D j) y)
      atTop (𝓝 (∫ y, XT.profile n s B y)))
    {A L : ℝ} (ht : ∀ y>0, Tendsto (fun j => (volume.real (level (f₁ j) y) -
        volume.real (slice (g₁ j) (M (f₁ j)) y))/D j)
        atTop (𝓝 ((T s y)^(n-1)*(A*T s y+L)))) :
    ∀ y>0, Tendsto (fun j => (volume.real (level (f₁ j) y) -
        volume.real (slice (g₁ j) (M (f₁ j)) y))/D j) atTop (𝓝 0) := by
  let e := fun j => XU.density (f₁ j) (g₁ j) (D j)
  let q := fun j => signedLoss (f₁ j) (g₁ j) (D j)
  let H := fun y => Real.exp (-y)*(T s y^(n-1)*(A*T s y+L))
  have hi : ∀ᶠ j in atTop, Integrable (e j) ∧ Integrable (q j) ∧
      (∫ y, q j y)=0 ∧ ∀ y, |q j y| ≤ e j y := by
    filter_upwards [hg] with j hj
    exact ⟨XU.density_int hj.1 hj.2.1 _,signed_int hj.1 hj.2.1 (hD j)⟩
  have hq (y : ℝ) (hy : 0<y) : Tendsto (fun j => q j y) atTop (𝓝 (H y)) := by
    simpa only [q,H,signedLoss,←mul_div_assoc] using (ht y hy).const_mul (Real.exp (-y))
  have hw : (∫ y in Ioi 0, XT.profile n s B y)=∫ y, XT.profile n s B y := by
    rw [← integral_indicator measurableSet_Ioi,XT.profile,indicator_indicator,inter_self]
  have h₀ := cancel hi (profile_int hn hs B) hw (force_int hn hs A L) he
    (ha.mono fun _ h _ => h) hq
  obtain ⟨h₁,h₂⟩ := force (B:=B) hn hs h₀ (by
    filter_upwards [ha] with y hy
    intro hy'
    exact le_of_tendsto_of_tendsto (hq y hy').abs hy (hi.mono fun _ hj => hj.2.2.2 y))
  simpa only [h₁,h₂,zero_mul,zero_add,mul_zero] using ht

end Planar.ZZ
