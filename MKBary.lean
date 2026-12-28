import MKCheb

/-! Every finite positive measure on the compactified knot interval generates an admissible profile. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

variable {i : ℕ} {w : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {μ : Measure ℝ}

def basis (I : Set ℝ) (w : ℝ → ℝ) (t p : ℝ) := project p t / transform I w p

def bary (I : Set ℝ) (w : ℝ → ℝ) (μ : Measure ℝ) (t : ℝ) :=
  ∫ p, basis I w t p ∂μ

theorem basis_cont (h : System I 1 w η k) (hx : x ∈ I) :
    ContinuousOn (basis I w x) (Icc 0 (lastPoint I)) :=
  (project_cont (h.dom.pos _ hx) _).div (transform_cont h.dom h.wc (unit_weight h))
    (fun _ hp => (transform_pos h.dom h.wc (unit_weight h) h.wp hp).ne')

theorem basis_adm (h : System I 1 w η k) (hx : x ∈ Icc 0 (lastPoint I)) :
    Adm I (fun t => basis I w t x) := by
  have hp := transform_pos h.dom h.wc (unit_weight h) h.wp hx
  have hv := project_adm h.dom hx
  refine ⟨fun t ht => div_nonneg (hv.nn _ ht) hp.le,fun _ hu _ hv' hxy =>
    div_le_div_of_nonneg_right (hv.mono hu hv' hxy) hp.le,h.dom.convex,?_⟩
  intro u hu v hv' a b ha hb he
  simp only [basis,smul_eq_mul,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (hv.conc.2 hu hv' ha hb he) hp.le

theorem compact_int [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 (lastPoint I))
    (hf : ContinuousOn f (Icc 0 (lastPoint I))) : Integrable f μ := by
  have he := hf.integrableOn_compact (μ:=μ) isCompact_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at he

theorem bary_adm (h : System I 1 w η k) [IsFiniteMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 (lastPoint I)) :
    Adm I (bary I w μ) := by
  have hi (t) (ht : t ∈ I) := compact_int hs (basis_cont h ht)
  refine ⟨?_,?_,h.dom.convex,?_⟩
  · intro t ht
    exact integral_nonneg_of_ae (hs.mono fun _ hx => (basis_adm h hx).nn _ ht)
  · intro u hu v hv he
    exact integral_mono_ae (hi _ hu) (hi _ hv)
      (hs.mono fun _ hx => (basis_adm h hx).mono hu hv he)
  intro u hu v hv a b ha hb he
  have hz := h.dom.convex hu hv ha hb he
  simp only [smul_eq_mul] at hz ⊢
  rw [bary,bary,bary,← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi _ hu).const_mul a) ((hi _ hv).const_mul b)]
  refine integral_mono_ae (((hi _ hu).const_mul a).add ((hi _ hv).const_mul b)) (hi _ hz) ?_
  filter_upwards [hs] with p hp
  exact (basis_adm h hp).conc.2 hu hv ha hb he

end Planar.MT

