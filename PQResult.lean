import PQCover
import PQAxis
import PMFiber

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PQ
open Dimension NP NJ KY LD LY OD PJ
variable {G : Profile₂} {p q : Dual 2} {a b x y z : Space 2}
  {A B c t r : ℝ} {ω : Dir 2}

variable {γ : Dir 2 → ℝ} {R D : ℝ}

/-- Any a.e. statement established separately on each supporting normal
holds a.e. on the entire contact set, with no common null-set assumption. -/
theorem on_contact (hx : x ∈ G.body) {P : Dir 2 → Prop}
    (ht : ∀ p : Dual 2, p ∈ bodyPolar G.body → p x=1 →
      ∀ᵐ ω ∂σ 2, normal G ω = p → P ω) :
    ∀ᵐ ω ∂σ 2, normal G ω x=1 → P ω := by
  have hh (p : Dual 2) :
      ∀ᵐ ω ∂σ 2, normal G ω x=1 → normal G ω=p → P ω := by
    by_cases hp : p ∈ face G x
    · filter_upwards [ht p hp.1 hp.2] with ω hω
      exact fun _ => hω
    filter_upwards [normal_ae G] with ω hn
    intro hω he
    exact (hp (he ▸ (show normal G ω ∈ face G x from ⟨hn.1.1,hω⟩))).elim
  obtain ⟨p,q,hpq⟩ := cover hx
  filter_upwards [hpq,hh p,hh q] with ω hω hp hq
  intro h
  exact (hω h).elim (hp h) (hq h)

/-- On the zero-support locus the conditional mean is an ordinary atomic
average. Each angular atom has a uniform folded coordinate. -/
theorem zero_fiber (hx : x ∈ G.body)
    (hm : AEMeasurable γ (σ 2)) (hb : ∀ᵐ ω ∂σ 2, |γ ω|≤R) :
    ∀ᵐ ω ∂σ 2, normal G ω x=1 →
      let p := normal G ω
      let m := ∫ η : Dir 2, if normal G η=p then (G.r η)^2 else 0 ∂σ 2
      p ∈ bodyPolar G.body ∧ 0 < m ∧
      (∫ η : Dir 2, if normal G η=p then (G.r η)^2*γ η else 0 ∂σ 2) =
        m*PM.average G γ ω ∧
      ∃ (q : Dual 2) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧ ∀ φ : ℝ → ℝ, Measurable φ →
        (∫ η : Dir 2, if normal G η=p then
          (G.r η)^2*φ (PE.axis q x A B (location G η)) else 0 ∂σ 2) =
          m*(∫ t, φ t ∂LB.unit) := by
  apply on_contact hx
  intro p hp hpx
  filter_upwards [PM.fiber_pos G p,PM.fiber G hm hb p] with ω h₁ h₂
  intro he
  rw [he]
  exact ⟨hp,h₁ he,h₂ he,axis_measurable hp hx hpx⟩

/-- A uniform lower estimate on each contact fiber gives the lower estimate
for the conditional mean at almost every zero-support direction. -/
theorem lower (hx : x ∈ G.body) (hm : AEMeasurable γ (σ 2))
    (hb : ∀ᵐ ω ∂σ 2, |γ ω|≤R)
    (hl : ∀ p : Dual 2, p ∈ bodyPolar G.body → p x=1 →
      (∫ η : Dir 2, if normal G η=p then (G.r η)^2 else 0 ∂σ 2)*D ≤
      (∫ η : Dir 2, if normal G η=p then (G.r η)^2*γ η else 0 ∂σ 2)) :
    ∀ᵐ ω ∂σ 2, normal G ω x=1 → D ≤ PM.average G γ ω := by
  filter_upwards [zero_fiber hx hm hb] with ω hω
  intro he
  obtain ⟨hp,hpos,hint,_⟩ := hω he
  exact le_of_mul_le_mul_left ((hl _ hp he).trans_eq hint) hpos

end Planar.PQ
