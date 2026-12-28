import PQPolar

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PQ
open Dimension NP NJ KY LD LY OD PJ
variable {G : Profile₂} {p q : Dual 2} {a b x y z : Space 2}
  {A B c t r : ℝ} {ω : Dir 2}

/-- Active normalized normals in the relative interior of the polar face
would force both endpoints to support the same regular radial position. -/
private theorem endpoint (h : face G x = segment ℝ p q)
    (hy : location G ω ∈ G.body)
    (hn : Contact G ω (normal G ω)) (hr : Regular G ω (normal G ω))
    (hx : normal G ω x = 1) : normal G ω=p ∨ normal G ω=q := by
  have hp : p ∈ face G x := h.symm ▸ left_mem_segment ℝ p q
  have hq : q ∈ face G x := h.symm ▸ right_mem_segment ℝ p q
  have hm : normal G ω ∈ face G x := ⟨hn.1,hx⟩
  rw [h,segment_eq_image] at hm
  obtain ⟨t,ht,he⟩ := hm
  rcases ht.1.eq_or_lt with ht'|ht'
  · left
    simpa [← ht'] using he.symm
  right
  let y := location G ω
  have h₀ : normal G ω y = 1 := by rw [show y=G.r ω • ω.1 from rfl,map_smul,smul_eq_mul,hn.2]
  have he' : (1-t)*p y+t*q y=1 := by
    have hi := congrArg (fun f : Dual 2 => f y) he
    simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,h₀] using hi
  have h₁ : q y = 1 := by
    apply le_antisymm (hq.1 y hy)
    apply le_of_mul_le_mul_left _ ht'
    have h₂ := mul_le_mul_of_nonneg_left (hp.1 y hy) (sub_nonneg.mpr ht.2)
    linarith only [h₂,he']
  apply Eq.symm
  apply hr
  exact ⟨hq.1,by simpa only [y,location,map_smul,smul_eq_mul] using h₁⟩

/-- All regular radial positions whose normal supports x are accounted
for by at most two covectors. No smoothness of the body is assumed. -/
theorem cover (_hx : x ∈ G.body) :
    ∃ p q : Dual 2, ∀ᵐ ω ∂σ 2, normal G ω x=1 → normal G ω=p ∨ normal G ω=q := by
  by_cases h : (face G x).Nonempty
  · obtain ⟨p,q,he⟩ := face_segment h
    refine ⟨p,q,?_⟩
    filter_upwards [normal_ae G,G.ray] with ω hn hy
    exact endpoint he hy.2.1 hn.1 hn.2
  refine ⟨0,0,?_⟩
  filter_upwards [normal_ae G] with ω hn
  exact fun h' => (h ⟨_,hn.1.1,h'⟩).elim

def atoms (G : Profile₂) (x : Space 2) :=
  {p ∈ face G x | 0 < σ 2 {ω | normal G ω = p}}

private theorem atom_ae (G : Profile₂) (p : Dual 2) :
    ∀ᵐ ω ∂σ 2, normal G ω=p → 0 < σ 2 {ω | normal G ω=p} := by
  rcases eq_or_lt_of_le (zero_le (σ 2 {ω | normal G ω = p})) with h|h
  · have hn : ∀ᵐ ω ∂σ 2, normal G ω ≠ p := by
      rw [ae_iff]
      simpa using h.symm
    exact hn.mono fun _ hi hh => (hi hh).elim
  exact Eventually.of_forall fun _ _ => h

theorem cover_atoms (hx : x ∈ G.body) :
    (atoms G x).Finite ∧
      ∀ᵐ ω ∂σ 2, normal G ω x=1 → normal G ω ∈ atoms G x := by
  obtain ⟨p,q,h⟩ := cover hx
  constructor
  · refine (Set.finite_singleton q |>.insert p).subset ?_
    intro r hr
    by_contra hn
    apply hr.2.ne'
    have h₁ : ∀ᵐ ω ∂σ 2, normal G ω ≠ r := by
      filter_upwards [h] with ω hω
      intro he
      have h₂ := hω (he.symm ▸ hr.1.2)
      rw [he] at h₂
      exact hn h₂
    rw [ae_iff] at h₁
    simpa using h₁
  filter_upwards [h,normal_ae G,atom_ae G p,atom_ae G q] with ω hω hn hp hq
  intro he
  refine ⟨⟨hn.1.1,he⟩,?_⟩
  rcases hω he with h'|h'
  · rw [h']
    exact hp h'
  rw [h']
  exact hq h'

end Planar.PQ
