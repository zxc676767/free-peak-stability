import PXRestore

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ}
  {w : Ω → ℝ} {U V K : Set (Space 2)} {C : Set KG.E} {ω : Ω}
  {x : Space 2} {z : KG.E} {k : ℝ}

/-- A test using only width, the two edge lengths, and the horizontal
coordinate of the vertex. Neither interior graph is prescribed. -/
def Eligible (S : KG.Profile A) (t d p k g : ℝ) : Prop :=
  S.width*d=2*p ∧
  ((t=S.left ∧ d≤(p+g)*size S 0 ∧ d≤(p+k)*size S 1) ∨
    (t=S.left+S.width ∧ d≤(p+g)*size S 1 ∧ d≤(p+k)*size S 0))

theorem eligible_of_located {S : KG.Profile A} (h : Parallel S d p g)
    (hl : Located S t d p k g) : Eligible S t d p k g := by
  refine ⟨h.dist,?_⟩
  rcases hl with ⟨he,ho⟩|⟨he,ho⟩
  · exact .inl ⟨he,ho.2.2.1,ho.2.2.2.1⟩
  exact .inr ⟨he,ho.2.2.1,ho.2.2.2.1⟩

theorem eligible_iff {S : KG.Profile A} (hv : volume.real A=1) (hd : 0<d)
    (hk : 0<k) (hp : k<p) (hR : 0<p+g) (hb : p^2≤g*k) :
    Eligible S t d p k g ↔ Parallel S d p g ∧ Located S t d p k g := by
  refine ⟨?_,fun h => eligible_of_located h.1 h.2⟩
  rintro ⟨hw,hl⟩
  have hkg : k≤g := le_of_mul_le_mul_right (by nlinarith only [hk,hp,hb]) hk
  have ht (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (he : d ≤ (p+k)*size S u) :
      d ≤ (p+g)*size S u :=
    he.trans (mul_le_mul_of_nonneg_right (by linarith only [hkg]) (size_nonneg S hu))
  have hends : d ≤ (p+g)*size S 0 ∧ d ≤ (p+g)*size S 1 := by
    rcases hl with ⟨_,h₁,h₂⟩|⟨_,h₁,h₂⟩
    · exact ⟨h₁,ht 1 (right_mem_Icc.mpr zero_le_one) h₂⟩
    exact ⟨ht 0 (left_mem_Icc.mpr zero_le_one) h₂,h₁⟩
  have hh (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : d ≤ (p+g)*size S u := by
    have hc := add_le_add (chord_bound S.concaveHi hu) (chord_bound S.concaveLo hu)
    have hu' := mul_le_mul_of_nonneg_left hc hR.le
    have hz := mul_le_mul_of_nonneg_left hends.1 (sub_nonneg.mpr hu.2)
    have hy := mul_le_mul_of_nonneg_left hends.2 hu.1
    unfold chord at hu'
    unfold size at hz hy ⊢
    linarith only [hu',hz,hy]
  have hc := area_control S hv hw hd
  have h : Parallel S d p g :=
    ⟨hw,hh,fun _ hu => pos_of_mul_pos_right (hd.trans_le (hh _ hu)) hR.le,hc.1,hc.2⟩
  refine ⟨h,?_⟩
  rcases hl with ⟨he,_,h₂⟩|⟨he,_,h₂⟩
  · exact .inl ⟨he,ordered h hk hp (h.pos 0 (left_mem_Icc.mpr zero_le_one)) rfl
      hends.1 h₂⟩
  exact .inr ⟨he,ordered h hk hp (h.pos 1 (right_mem_Icc.mpr zero_le_one)) (add_comm _ _)
    hends.2 h₂⟩

end Planar.PX
