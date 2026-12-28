import IACBound
import LYResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}
open KY
variable {A : ℝ} {D : Dual n → ℝ}

/-- Wulff correction in the chart based at zero. This definition uses the entire
closed polar, so no assumption of positive homogeneity is needed. -/
def cut (C : Set (Space n)) (δ : ℝ) (D : Dual n → ℝ) :=
  {y | ∀ p∈bodyPolar C, p y ≤ 1+δ*D p}

def chart [Nontrivial (Space n)] (h : PR.Solid C) (hz : 0∈interior C) :=
  LD.ofBody volume h.convex hz h.compact

theorem sandwich (hs : PR.Solid C) (hz : 0∈interior C)
    (hd : 0<δ) (ha : 0<A) (hsmall : δ*A<1/2)
    (hb : ∀ p∈bodyPolar C, |D p|≤A) :
    (1-δ*A) • C ⊆ cut C δ D ∧ cut C δ D ⊆ (1+2*(δ*A)) • C := by
  constructor
  · rintro _ ⟨y,hy,rfl⟩ p hp
    rw [map_smul,smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (hp _ hy) (by linarith : 0≤1-δ*A)
    linarith only [h,mul_le_mul_of_nonneg_left (abs_le.mp (hb p hp)).1 hd.le]
  intro y hy
  have ha' := mul_pos hd ha
  have hv : 0<1+2*(δ*A) := by positivity
  refine ⟨(1+2*(δ*A))⁻¹ • y,interior_subset ?_,smul_inv_smul₀ hv.ne' _⟩
  by_contra h
  obtain ⟨p,hp,he,_⟩ := touch hs.convex hz h
  rw [map_smul,smul_eq_mul,inv_mul_eq_div,div_eq_iff hv.ne'] at he
  linarith only [he,hy p hp,ha',mul_le_mul_of_nonneg_left (abs_le.mp (hb p hp)).2 hd.le]

theorem realize [Nontrivial (Space n)] (hs : PR.Solid C) (hz : 0∈interior C)
    (hd : 0<δ) (ha : 0<A) (hsmall : δ*A<1/2)
    (hc : Continuous D) (hb : ∀ p∈bodyPolar C, |D p|≤A) :
    ∃ (ht : PR.Solid (cut C δ D)) (hw : 0∈interior (cut C δ D)),
      LY.Perturb (chart hs hz) (chart ht hw) A δ (fun p _ => D p) := by
  obtain ⟨R,hR⟩ := hs.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  let B := 3*(|R|+1)
  have hB : 0<B := by unfold B; positivity
  have hu : C ⊆ closedBall 0 (B/3) := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    have h : ‖x‖≤R := hR x hx
    unfold B
    linarith only [h,le_abs_self R]
  obtain ⟨J,he,h⟩ := LZ.realize (chart hs hz) B A δ (fun p _ => D p) hB hd ha.le hsmall hu
    (fun p _ => concaveOn_const _ (convex_closedBall _ _))
    (hc.comp continuous_fst) (fun p hp _ _ => hb p hp)
  have he' : J.body=cut C δ D := by
    rw [he]
    refine Set.Subset.antisymm (fun _ hy => hy.2) ?_
    intro x hx
    refine ⟨?_,hx⟩
    obtain ⟨y,hy,rfl⟩ := (sandwich hs hz hd ha hsmall hb).2 hx
    have hl := mem_closedBall_zero_iff.mp (hu hy)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<1+2*(δ*A))]
    linarith only [hl,hB,mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg y)]
  have hs' : PR.Solid J.body := by
    refine ⟨J.hk,J.hc,ENNReal.toReal_pos ?_ J.hk.measure_lt_top.ne⟩
    exact ne_of_gt ((isOpen_interior.measure_pos volume ⟨0,J.hi⟩).trans_le
      (measure_mono interior_subset))
  rw [←he']
  exact ⟨hs',J.hi,h.cap,h.active,h.bound⟩

end Planar.IAC
