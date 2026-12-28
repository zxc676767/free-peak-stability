import LPSurface
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension KG LP
variable {A B : Set E} {a b : ℝ}

def topVal (A : Set E) (p : E) := sSup ((fun x : E => p.1*x.1+p.2*x.2) '' A)

theorem attain (h : KL.Body A) (p : E) :
    ∃ x ∈ A, topVal A p = p.1*x.1+p.2*x.2 ∧
    ∀ y ∈ A, p.1*y.1+p.2*y.2 ≤ p.1*x.1+p.2*x.2 := by
  obtain ⟨x,hx,hm⟩ := h.compact.exists_isMaxOn h.nonempty
    (show Continuous (fun x : E => p.1*x.1+p.2*x.2) by fun_prop).continuousOn
  refine ⟨x,hx,IsGreatest.csSup_eq ⟨⟨x,hx,rfl⟩,?_⟩,fun _ hy => hm hy⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hm hy

theorem top_mul (h : KL.Body A) {p : E} (f : E → ℝ) (ha : 0<a)
    (he : ∀ x : E, f x*a=p.1*x.1+p.2*x.2) :
    sSup (f '' A)*a=topVal A p := by
  obtain ⟨x,hx,ht,hm⟩ := attain h p
  rw [ht,← he]
  congr 1
  apply IsGreatest.csSup_eq
  refine ⟨⟨x,hx,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact le_of_mul_le_mul_right (by rw [he,he]; exact hm y hy) ha

theorem horiz (h : KL.Body A) (a : ℝ) :
    max a 0 * right A - max (-a) 0 * left A = topVal A (a,0) := by
  obtain ⟨x,hx,hm⟩ := h.compact.exists_isMaxOn h.nonempty continuous_fst.continuousOn
  obtain ⟨y,hy,hn⟩ := h.compact.exists_isMinOn h.nonempty continuous_fst.continuousOn
  have hr : right A=x.1 := IsGreatest.csSup_eq ⟨⟨x,hx,rfl⟩,by
    rintro _ ⟨z,hz,rfl⟩; exact hm hz⟩
  have hl : left A=y.1 := IsLeast.csInf_eq ⟨⟨y,hy,rfl⟩,by
    rintro _ ⟨z,hz,rfl⟩; exact hn hz⟩
  rw [hr,hl]
  obtain ⟨z,hz,ht,hu⟩ := attain h (a,0)
  simp only [zero_mul,add_zero] at ht hu
  rcases le_total 0 a with ha|ha
  · rw [max_eq_left ha,max_eq_right (neg_nonpos.mpr ha),zero_mul,sub_zero,ht]
    exact le_antisymm (hu x hx) (mul_le_mul_of_nonneg_left (hm hz) ha)
  rw [max_eq_right ha,max_eq_left (neg_nonneg.mpr ha),zero_mul,neg_mul,zero_sub,neg_neg,ht]
  exact le_antisymm (hu y hy) (mul_le_mul_of_nonpos_left (hn hz) ha)

end Planar.OA
