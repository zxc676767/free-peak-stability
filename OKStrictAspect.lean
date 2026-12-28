import OKStrictZ


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {F L : ℝ → ℝ}

theorem aspect_strict (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c) :
    c<0 ∧ 1<F c/F (-c) := by
  letI := ν_prob hs
  have hcn := peak_nonpos hs hq hp
  have heq := (at_peak hs (left hs) hq hp).2.1
  have h₁ := (fit hs hq (at_peak hs (left hs) hq hp)).2.1
  have hq' := hq
  obtain ⟨⟨_,hf⟩,⟨_,hl⟩⟩ := hq
  have h0 : (0:ℝ)∈Ioo (-1:ℝ) 1 := by norm_num
  have hz := HP.quantile_pos hf h0
  have hg : F 0 < other F L 0 := by
    rw [other,neg_zero]
    apply (Real.lt_sqrt hz.le).mpr
    rw [sq]
    exact mul_lt_mul_of_pos_left (strict_tilt hs hf hl) hz
  have hle : F 0 ≤ FG.objective F L c :=
    (show F 0 ≤ min (F 0) (other F L 0) from le_min le_rfl hg.le).trans
      (hp.2.2 (Ioo_subset_Icc_self h0))

  have hn : c<0 := hcn.lt_of_ne (by
    intro h
    subst c
    have ht := threshold hs (left hs) hq' hp hg
    rw [add_zero] at ht
    exact (LB.strict_Z hs).ne ht)
  have hx := median_side hf (Z_meas s) ((Z_pos hs).mono fun _ h => h.le) (Z_atomless hs 1)
    (left hs).1 h0 (FG.neg_mem (Ioo_subset_Icc_self hp.1)) le_rfl (neg_pos.mpr hn)
  exact ⟨hn,(one_lt_div h₁).mpr (hx.trans_le (hle.trans_eq heq))⟩

theorem interval_gt (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c) :
    interval F L c ⊆ Ioi 1 :=
  fun _ hu => (aspect_strict hs hq hp).2.trans_le hu.1


end Planar.OK
