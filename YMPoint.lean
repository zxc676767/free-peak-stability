import YMCharge
import YPResult
import YRVariable
import YUGap
import ZTMotion
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YM
open Ref YR
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {W : ℕ → Set (Space (m+2))} {β y t s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


open OP
variable {U : Dir (m+2) → ℝ} {g : ℕ → Space (m+2) → ℝ}
  {b : ℕ → ℝ} {X : ℕ → Space (m+2)} {c v u : ℝ}

theorem lower_mul {z r a : ℝ} {A B : ℕ → ℝ}
    (ha : 0<a) (ht : Tendsto A atTop (𝓝 a))
    (hz : ∀ t<z, ∀ᶠ j in atTop, t<B j) (hr : r<a*z) :
    ∀ᶠ j in atTop, r≤A j*B j := by
  obtain ⟨t,ht₁,ht₂⟩ := exists_between ((div_lt_iff₀' ha).mpr hr)
  filter_upwards [ht.eventually_const_lt ha,(ht.mul_const t).eventually_const_lt
    ((div_lt_iff₀' ha).mp ht₁),hz t ht₂] with j hj hj' hj''
  exact hj'.le.trans (mul_le_mul_of_nonneg_left hj''.le hj.le)

theorem point (hb : Tendsto b atTop (𝓝 β))
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hg : ∀ᶠ j in atTop, Law s (G j) ∧ Law s (g j) ∧ PR.Solid (W j) ∧
      0∈interior (W j) ∧ ∀ y>0, HI.slice (g j) (M (G j)) y =
        shell (W j) ((l j*d j) • X j) (T s y+2*l j+l j*d j*b j))
    (hi : Integrable U (σ (m+2))) (hy : 0<y)
    {A : ℕ → Set (Space (m+2))}
    (ha : ∀ᶠ j in atTop, PR.Solid (A j) ∧ 0∈interior (A j)) :
    let S := fun j => trial s (l j) (d j) (G j) (b j) (X j) y
    let D := fun j => l j*d j
    (∀ᶠ j in atTop, PR.Solid (S j) ∧ 0∈interior (S j)) →
    Strong (fun j ω => (power (S j) ω-power (A j) ω)/(((m+2:ℕ):ℝ)*D j))
      (fun ω => ((T s y)⁻¹-YH.q (m+2) s)*U ω) →
    ∀ (p : ℕ → ℕ), StrictMono p →
      Tendsto (fun j => YP.up U (A (p j)) (W (p j)) (D (p j))) atTop (𝓝 u) →
      Tendsto (fun j => YP.down U (A (p j)) (W (p j)) (D (p j))) atTop (𝓝 v) →
      ∀ r<YF.test (m+2) s c (YJ.plus (σ (m+2)) U) (YJ.minus (σ (m+2)) U) u v y,
        ∀ᶠ j in atTop, r≤charged (G (p j)) (g (p j)) (D (p j)) c y := by
  intro S D hS h p hp hu hv r hr
  have ht := hp.tendsto_atTop
  have hw := hg.mono fun _ hj => And.intro hj.2.2.1 hj.2.2.2.1
  have he := YP.pointwise (D:=D ∘ p) (s:=s) (y:=y) (H:=A ∘ p) (B:=W ∘ p) (S:=S ∘ p)
    (by omega) hi (ht.eventually ha) (ht.eventually hS) (ht.eventually hw)
    (fun _ => mul_pos (hl _) (hd _)) hu hv ⟨ht.eventually h.seq,h.lim,h.error.comp ht⟩ c
  have hn := (variable_denom s y hb hl' hd').comp ht
  have hp' := XT.w_pos (m+2) s hy
  have hq := lower_mul hp' ((hn.pow (m+2)).const_mul (Real.exp (-y))) he hr
  filter_upwards [ht.eventually hg,hn.eventually_const_lt (T_pos s hy),hq] with j hj hj' hq'
  rw [show D (p j)=l (p j)*d (p j) from rfl,
    at_shell hj.1 hj.2.1 (X (p j)) (β:=b (p j)) hj' (hj.2.2.2.2 y hy)]
  exact hq'

end Planar.YM
