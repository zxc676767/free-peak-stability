import NLGeom

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NL
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}

def gaugePeak (s : ℝ) (C : Set (Space n)) :=
  (volume.real C * BP.moment n (T s) 0)⁻¹

def gaugeSection (s a : ℝ) (C : Set (Space n)) (p : Space n) (y : ℝ) :=
  let d := Real.log (a / gaugePeak s C)
  if d<y then BL.shell C p (T s (y-d)) else ∅

def geomCost (s u v a : ℝ) (A B C : Set (Space n)) (p : Space n) :=
  (∫ y, HG.delta (family s u v A B y) (gaugeSection s a C p y) * (a*Real.exp (-y)))/2

/-- No peak variable or density variable remains in this infimum.
The scale of C controls the peak, and p is its vertex. -/
def geomValue (s u v a : ℝ) (A B : Set (Space n)) :=
  sInf {c : ℝ | ∃ (p : Space n) (C : Set (Space n)), PR.Solid C ∧ 0∈C ∧
    geomCost s u v a A B C p = c}

theorem gaugePeak_pos (hs : 0<1+(n:ℝ)*s) (h : PR.Solid C) : 0<gaugePeak s C :=
  inv_pos.mpr (mul_pos h.pos (BP.mass_pos (BP.T_arc s) hs))

theorem gaugeSection_eq (hs : 0<1+(n:ℝ)*s) (ha : 0<a)
    (h : PR.Solid C) (h₀ : 0∈C) (p : Space n) :
    gaugeSection s a C p =ᵐ[volume] HI.slice (TD.gauge s (gaugePeak s C) C p) a := by
  let m := gaugePeak s C
  let d := Real.log (a/m)
  have hm : 0<m := gaugePeak_pos hs h
  filter_upwards [show ∀ᵐ y : ℝ, y ≠ d from by rw [ae_iff];simp] with y hy
  have he : a*Real.exp (-y) = m*Real.exp (-(y-d)) := by
    rw [neg_sub,sub_eq_add_neg,Real.exp_add,show Real.exp d=a/m from
      Real.exp_log (div_pos ha hm),← mul_assoc,mul_div_cancel₀ _ hm.ne']
  change (if d<y then BL.shell C p (T s (y-d)) else ∅) =
    {x | a*Real.exp (-y) ≤ TD.gauge s m C p x}
  rw [he]
  rcases lt_or_gt_of_ne hy with hy|hy
  · rw [if_neg (not_lt.mpr hy.le)]
    symm
    apply Set.eq_empty_of_forall_not_mem
    intro x hx
    have hl := lt_mul_of_one_lt_right hm (Real.one_lt_exp_iff.mpr
      (neg_pos.mpr (sub_neg.mpr hy)))
    exact (not_le.mpr hl) (le_trans hx (TD.bounds hm s C p x).2)
  rw [if_pos hy]
  exact Set.ext fun _ => (TD.level_gauge hm h h₀ (sub_pos.mpr hy)).symm

theorem geomCost_eq (hs : 0<1+(n:ℝ)*s) (ha : 0<a)
    (h : PR.Solid C) (h₀ : 0∈C) (p : Space n) :
    geomCost s u v a A B C p = NA.cost s u v a A B (TD.gauge s (gaugePeak s C) C p) := by
  unfold geomCost NA.cost
  apply congrArg (fun r : ℝ => r/2)
  apply integral_congr_ae
  filter_upwards [gaugeSection_eq hs ha h h₀ p] with y hy
  rw [hy]
  rfl

theorem value_eq_geom (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (ha : 0<a)
    (u v : ℝ) (A B : Set (Space n)) :
    NA.value s u v a A B = geomValue s u v a A B := by
  unfold NA.value geomValue
  apply congrArg sInf
  ext c
  constructor
  · rintro ⟨g,hg,he,hc⟩
    obtain ⟨p,C,h,h₀,hv,hg'⟩ := (TD.gauges hn hs hg.M_eq.1).mp ⟨hg,rfl,he⟩
    have hm : M g=gaugePeak s C := by
      rw [mul_assoc] at hv
      exact eq_inv_of_mul_eq_one_left hv
    rw [hm] at hg'
    rw [hg'] at hc
    exact ⟨p,C,h,h₀,(geomCost_eq hs ha h h₀ p).trans hc⟩
  rintro ⟨p,C,h,h₀,hc⟩
  have hp := gaugePeak_pos hs h
  have hv : gaugePeak s C * volume.real C * BP.moment n (T s) 0 = 1 := by
    rw [mul_assoc,gaugePeak,inv_mul_cancel₀
      (mul_pos h.pos (BP.mass_pos (BP.T_arc s) hs)).ne']
  obtain ⟨hg,_,he⟩ := TD.gauge_law hn hs hp h h₀ hv p
  exact ⟨_,hg,he,(geomCost_eq hs ha h h₀ p).symm.trans hc⟩

def objective (s u v : ℝ) (A B : Set (Space n)) :=
  geomValue s u v (peak s u v A B) A B

theorem Pair.geom_dist (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0<u) (hv : u<v)
    (h : Pair s u v A B) : FP.dist s (build s u v A B) = objective s u v A B := by
  have hf := (h.recovery hn hs hu hv).1
  rw [← h.value_eq_dist hn hs hu hv,value_eq_geom hn hs hf.M_eq.1,h.peak_eq hn hs hu hv]
  rfl

theorem Pair.geom_tv (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0<u) (hv : u<v)
    (h : Pair s u v A B) (hC : PR.Solid C) (h₀ : 0∈C) (p : Space n) :
    BL.tv (build s u v A B) (TD.gauge s (gaugePeak s C) C p) =
      geomCost s u v (peak s u v A B) A B C p := by
  have hv' : gaugePeak s C * volume.real C * BP.moment n (T s) 0 = 1 := by
    rw [mul_assoc,gaugePeak,inv_mul_cancel₀
      (mul_pos hC.pos (BP.mass_pos (BP.T_arc s) hs)).ne']
  have hf := (h.recovery hn hs hu hv).1
  have hg := (TD.gauge_law hn hs (gaugePeak_pos hs hC) hC h₀ hv' p).1
  rw [← h.peak_eq hn hs hu hv,geomCost_eq hs hf.M_eq.1 hC h₀ p,h.cost_eq_tv hn hs hu hv hg]

end Planar.NL
