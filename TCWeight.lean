import TCDecompose
import TCVariation
import MTWeight
import CXNoise

/-! The finite-dimensional lower bound in terms of the lifted CDF, density and centred upper tail. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {f g X w l : ℝ → ℝ} {a c t u x y z C : ℝ} {n : ℕ}

variable {s : ℝ}

theorem weighted_tail (s : ℝ) (hy : 0 < y) (G : ℝ → ℝ) :
    (∫ t in Ioi (Ref.T s y), G t * weight s t ∂volume.restrict (BP.interval s)) =
      ∫ t in Ioi y,G (Ref.T s t) * Real.exp (-t) := by
  let Z := (Ioi (Ref.T s y)).indicator G
  have he : (fun t => Z t * weight s t) =
      (Ioi (Ref.T s y)).indicator (fun t => G t * weight s t) := by
    ext t
    simp [Z,indicator]
  have he' : (fun t => Z (Ref.T s t) * Real.exp (-t)) =
      (Ioi y).indicator (fun t => G (Ref.T s t) * Real.exp (-t)) := by
    ext t
    simp [Z,indicator,(Ref.T_strict s).lt_iff_lt]
  have hh := MT.weighted (s:=s) Z
  rw [he,he',integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (show Ioi y ⊆ Ioi (0:ℝ) from Ioi_subset_Ioi hy.le)] at hh
  exact hh

theorem weight_tail (s : ℝ) (hy : 0 < y) :
    (∫ t in Ioi (Ref.T s y), weight s t ∂volume.restrict (BP.interval s)) = Real.exp (-y) := by
  simpa only [one_mul,integral_exp_neg_Ioi] using weighted_tail s hy (fun _ => 1)

theorem time_weight_tail (s : ℝ) (hy : 0 < y) :
    (∫ t in Ioi (Ref.T s y), BP.time s t * weight s t ∂volume.restrict (BP.interval s)) =
      (y+1)*Real.exp (-y) := by
  rw [weighted_tail s hy (BP.time s)]
  simp_rw [BP.time_T]
  obtain ⟨hi,he⟩ := CX.tail_moment y
  have hj := (integrableOn_exp_neg_Ioi y).integrable.const_mul (y+1)
  calc
    _ = ∫ t in Ioi y, Real.exp (-t)*(t-y-1) + (y+1)*Real.exp (-t) := by
      apply integral_congr_ae
      filter_upwards with t
      ring
    _ = _ := by rw [integral_add hi hj,he,zero_add,integral_const_mul,integral_exp_neg_Ioi]

theorem lower_lift (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hy : 0 < y) :
    let I := BP.interval s
    let w := MT.weight s
    let l := BP.time s
    let a := Ref.T s y
    let p := T I n w a * Real.exp (-y)
    let H := headMass I n w a
    let L := tailCost I n w l a
    let B := referenceMean I n w l
    F I n w a = H+p ∧ d I n w l (U I n w a)*F I n w a = L+(B-y-1)*p ∧
      H*(1-H-p) ≤ quotient I n w l a*(L+(B-y-1)*p) := by
  let I := BP.interval s
  let w := MT.weight s
  let l := BP.time s
  let a := Ref.T s y
  let p := T I n w a * Real.exp (-y)
  let H := headMass I n w a
  let L := tailCost I n w l a
  let B := referenceMean I n w l
  have h := MT.model hn hs
  have ha := MT.T_mem s hy
  have hF : F I n w a = H+p := (h.F_split ha).trans (by rw [weight_tail s hy])
  have he : d I n w l (U I n w a)*F I n w a = L+(B-y-1)*p := by
    rw [h.cost_identity ha,weight_tail s hy,time_weight_tail s hy]
    unfold L B p l w a I
    ring
  refine ⟨hF,he,?_⟩
  change H*(1-H-p) ≤ quotient I n w l a*(L+(B-y-1)*p)
  have hp := h.d_pos (mem_insert_of_mem (0:ℝ) ha)
  rw [← he,quotient,← mul_assoc,div_mul_cancel₀ _ hp.ne',
    show 1-H-p = 1-F I n w a by rw [hF];ring]
  exact h.lower_D ha

end Planar.TF

