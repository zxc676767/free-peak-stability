import TFDual
import TFSwap

/-! Vanishing of the certificate forces each nonzero layer to have
the same cutoff. Comparing to the value of the profile at one
interior point avoids any assumption on the total layer measure. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {R S X Y w l p : ℝ → ℝ} {a b t x y C θ : ℝ} {n : ℕ}

variable {α β : ℝ} {A : ℝ → ℝ}

theorem cut_zero (hn : 0 < n) (t : ℝ) (ht : 0 < t) : cutPow n 0 t = 0 := by
  rw [cutPow,zero_pow hn.ne',min_eq_right (pow_nonneg ht.le _)]

theorem Certificate.pivot (hp : Certificate I n p) :
    ∃ a ∈ insert 0 I, ∀ b ∈ insert 0 I, mass I p (clip n b) = 0 → b = a := by
  by_cases he : ∃ a ∈ insert 0 I, mass I p (clip n a) = 0
  · obtain ⟨a,ha,hz⟩ := he
    exact ⟨a,ha,fun b hb he => hp.unique _ hb _ ha he hz⟩
  exact ⟨0,mem_insert _ _,fun b hb hz => (he ⟨b,hb,hz⟩).elim⟩

namespace Model
variable (h : Model I n w l)
include h

theorem cut_mass (hp : Certificate I n p) (ha : a ∈ insert 0 I) :
    0 ≤ mass I p (cutPow n a) ∧
    (mass I p (cutPow n a) = 0 → a = 0 ∨ mass I p (clip n a) = 0) := by
  by_cases hz : a = 0
  · refine ⟨?_,fun _ => Or.inl hz⟩
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
    rw [hz,cut_zero h.dim t (h.dom.pos _ ht),zero_mul,Pi.zero_apply]
  have he : cutPow n a = clip n a := by funext t; rw [clip,if_neg hz,cutPow]
  rw [he]
  exact ⟨hp.nonneg a ha,fun e => Or.inr e⟩

theorem collapse_at (ha : a ∈ insert 0 I) (hα : 0 ≤ α)
    (hA : ∀ u, 0 ≤ A u) (he : Layers I n X α β A)
    (hα' : α ≠ 0 → a = 0) (hA' : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), A u = 0 ∨ A u = a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ I, X t = β*t^n+B*clip n a t := by
  obtain ⟨x,hx⟩ := h.dom.nonempty
  have hx' := h.dom.pos x hx
  have hm := h.clip_pos ha hx
  have hh : 0 ≤ X x-β*x^n := by
    rw [(he x hx).2]
    have hv : 0 ≤ ∫ u in Ioi (0:ℝ), cutPow n (A u) x :=
      integral_nonneg (fun u => le_min (pow_nonneg hx'.le _) (pow_nonneg (hA u) _))
    linarith only [hα,hv]
  refine ⟨(X x-β*x^n)/clip n a x,div_nonneg hh hm.le,?_⟩
  intro t ht
  have h₀ : clip n a x * α = clip n a t * α := by
    rcases eq_or_ne α 0 with hz|hz
    · simp [hz]
    simp [clip,hα' hz]
  have h₁ : clip n a x * (∫ u in Ioi (0:ℝ), cutPow n (A u) t) =
      clip n a t * (∫ u in Ioi (0:ℝ), cutPow n (A u) x) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hA'] with u hu
    rcases hu with hu|hu
    · rw [hu,cut_zero h.dim t (h.dom.pos t ht),cut_zero h.dim x hx',mul_zero,mul_zero]
    rw [hu]
    by_cases hz : a = 0
    · rw [hz,cut_zero h.dim t (h.dom.pos t ht),cut_zero h.dim x hx',mul_zero,mul_zero]
    rw [clip,clip,if_neg hz,if_neg hz,cutPow,cutPow,mul_comm]
  rw [(he t ht).2,(he x hx).2]
  field_simp
  linarith only [h₀,h₁]

theorem collapse (hx : Fit I n X) (hp : Certificate I n p)
    (hα : 0 ≤ α) (ha : Measurable A)
    (ha' : ∀ u, A u = 0 ∨ A u ∈ I) (he : Layers I n X α β A) :
    0 ≤ mass I p X ∧ (mass I p X = 0 → ∃ a ∈ insert 0 I, ∃ B : ℝ,
      0 ≤ B ∧ ∀ t ∈ I, X t = β*t^n+B*clip n a t) := by
  have hA (u) : 0 ≤ A u := by
    rcases ha' u with hu|hu
    · exact hu.ge
    exact (h.dom.pos _ hu).le
  obtain ⟨hi,hs⟩ := swap h.dom hx hp.good ha hA he
  have h₀ : (fun _ : ℝ => (1:ℝ)) = clip n 0 := by ext; simp [clip]
  rw [hp.ref,mul_zero,add_zero,h₀] at hs
  have hnn (u) := h.cut_mass hp (show A u ∈ insert 0 I from mem_insert_iff.mpr (ha' u))
  have h₁ := mul_nonneg hα (hp.nonneg 0 (mem_insert _ _))
  have h₂ : 0 ≤ ∫ u in Ioi (0:ℝ), mass I p (cutPow n (A u)) :=
    integral_nonneg (fun u => (hnn u).1)
  refine ⟨hs.symm ▸ add_nonneg h₁ h₂,?_⟩
  intro hz
  obtain ⟨a,ha,hb⟩ := hp.pivot
  have hh : (∫ u in Ioi (0:ℝ), mass I p (cutPow n (A u))) = 0 :=
    by linarith only [hs,hz,h₁,h₂]
  have hhh : α * mass I p (clip n 0) = 0 := by linarith only [hs,hz,h₁,h₂]
  refine ⟨a,ha,h.collapse_at ha hα hA he ?_ ?_⟩
  · intro hne
    exact (hb 0 (mem_insert _ _) ((mul_eq_zero.mp hhh).resolve_left hne)).symm
  have hv := (integral_eq_zero_iff_of_nonneg (fun u => (hnn u).1) hi).mp hh
  filter_upwards [hv] with u hu
  exact ((hnn u).2 hu).imp_right (hb _ (mem_insert_iff.mpr (ha' u)))

end Model

end Planar.TF
