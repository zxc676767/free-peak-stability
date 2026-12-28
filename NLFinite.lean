import NLGauge

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NL
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}

theorem Pair.moments_int (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0<u) (hv : u<v)
    (h : Pair s u v A B) {j : ℕ} (hj : j≤2) :
    IntegrableOn (fun y => Real.exp (-y)*volume.real (bridge A B (frac s u v y))*y^j)
      (Ioi (0:ℝ)) := by
  have hc := section_flow hu hv h.first h.last h.nested h.start
  have hi := BP.moment_int (flow_root hn hc s) hs hj
  simpa only [root,CX.rroot measureReal_nonneg hn,sectionAt,frac] using hi

theorem Pair.geom_int (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0<u) (hv : u<v)
    (h : Pair s u v A B) (hC : PR.Solid C) (h₀ : 0∈C) (p : Space n) :
    let a := peak s u v A B
    Integrable (fun y => HG.delta (family s u v A B y) (gaugeSection s a C p y) *
      (a * Real.exp (-y))) := by
  intro a
  have hg' : gaugePeak s C * volume.real C * BP.moment n (T s) 0 = 1 := by
    rw [mul_assoc,gaugePeak,inv_mul_cancel₀
      (mul_pos hC.pos (BP.mass_pos (BP.T_arc s) hs)).ne']
  have hg := (TD.gauge_law hn hs (gaugePeak_pos hs hC) hC h₀ hg' p).1
  obtain ⟨hf,_,he⟩ := build_pair hn hs hu hv h.first h.last h.nested h.start
  have hp : M (build s u v A B) = a := h.peak_eq hn hs hu hv
  have ha := hf.M_eq.1.trans_eq hp
  refine (HI.height_tv ha hf hg).1.congr ?_
  filter_upwards [gaugeSection_eq hs ha hC h₀ p,
    show ∀ᵐ y : ℝ, y ≠ 0 from by rw [ae_iff];simp] with y hy hy'
  have h₁ : family s u v A B y = level (build s u v A B) y := by
    rcases lt_or_gt_of_ne hy' with ht|ht
    · rw [family,if_neg (not_lt.mpr ht.le)]
      symm
      apply Set.eq_empty_of_forall_not_mem
      intro x hx
      have hb := lt_mul_of_one_lt_right hf.M_eq.1 (Real.one_lt_exp_iff.mpr (neg_pos.mpr ht))
      exact (not_le.mpr hb) (le_trans hx (hf.M_eq.2 x))
    rw [family,if_pos ht]
    exact (he y ht.le).symm
  rw [HI.gap_slice ha hf hg,hy,h₁,level,hp]
  rfl

end Planar.NL
