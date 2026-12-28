import PRShape
import PRMass

/-! Inverse level-volume theorem in every positive dimension. The same
construction handles constant stretches, a plateau at the peak and
unbounded positive sets. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.PR
open Ref CX
variable {s : ℝ} {F : ℝ → ℝ}
open Dimension
variable {n : ℕ} {m a b u v : ℝ} {x y : Space n}

theorem scale_exists (hn : 0 < n) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ r > (0:ℝ),
      m * volume.real (Metric.closedBall (0 : Space n) (c*r)) = r^n := by
  let W := volume.real (Metric.closedBall (0 : Space n) 1)
  have hp : 0 < W := ENNReal.toReal_pos (Metric.measure_closedBall_pos volume
    (0 : Space n) zero_lt_one).ne' (isCompact_closedBall _ _).measure_lt_top.ne
  let c := ((m*W)⁻¹)^((n:ℝ)⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos hm hp)) _
  have he : c^n = (m*W)⁻¹ := Real.rpow_inv_natCast_pow
    (inv_pos.mpr (mul_pos hm hp)).le hn.ne'
  refine ⟨c,hc,fun r hr => ?_⟩
  rw [Measure.addHaar_real_closedBall' volume _ (mul_pos hc hr).le,
    show Module.finrank ℝ (Space n) = n by simp [Space],mul_pow,he]
  change m * ((m*W)⁻¹ * r^n * W) = _
  field_simp
  ring

theorem realize_balls {n : ℕ} {s M : ℝ} {F : ℝ → ℝ} (hn : 0 < n)
    (hM : 0 < M) (h : Arc s F) (h0 : BP.moment n F 0 = 1) :
    ∃ (f : Space n → ℝ) (c : ℝ), 0 < c ∧ ND.Law s f ∧ Dimension.M f = M ∧
      f 0 = M ∧ ∀ t > 0, ND.level f t = Metric.closedBall 0 (c*F t) ∧
        Dimension.M f * volume.real (ND.level f t) = (F t)^n := by
  obtain ⟨c,hc,he⟩ := scale_exists hn hM
  let f := (roof M (fun t => c * F t) : Space n → ℝ)
  have hf : Dimension.M f = M := roof_M hM (h.mul hc)
  have hl (t : ℝ) (ht : 0 < t) : ND.level f t = Metric.closedBall 0 (c*F t) :=
    roof_levels hM (h.mul hc) ht
  have hlev (t : ℝ) (ht : 0 < t) : {x | M * Real.exp (-t) ≤ f x} =
      Metric.closedBall 0 (c*F t) := by
    have ht' := hl t ht
    rw [ND.level,hf] at ht'
    exact ht'
  have hn₀ (x : Space n) : 0 ≤ f x := (roof_max hM _ _).1
  have hm₀ (x : Space n) : f x ≤ M := (roof_max hM _ _).2
  have hu : UpperSemicontinuous f := roof_usc hM (h.mul hc)
  obtain ⟨hi,hm⟩ := layer_mass hM hu.measurable hn₀ hm₀
    (fun t ht => by rw [hlev t ht]; exact isCompact_closedBall _ _)
    (fun t ht => by rw [hlev t ht]; exact he _ (h.pos t ht)) h0
  refine ⟨f,c,hc,⟨hn₀,hi,hm,hu,shape_of_cost (roof_cost hM (h.mul hc))⟩,hf,
    roof_zero hM (h.mul hc),fun t ht => ⟨hl t ht,?_⟩⟩
  rw [hf,hl t ht]
  exact he _ (h.pos t ht)

theorem realize {n : ℕ} {s M : ℝ} {F : ℝ → ℝ}
    (hn : 0 < n) (hs : 0 < 1 + (n:ℝ)*s) (hM : 0 < M)
    (h : CX.Arc s F) (h0 : BP.moment n F 0 = 1) :
    ∃ f : Dimension.Space n → ℝ, ND.Law s f ∧ Dimension.M f = M ∧
      ∀ t > 0, Dimension.M f * volume.real (ND.level f t) = (F t)^n := by
  -- The specified moment already supplies all required integrability.
  let _ := hs
  obtain ⟨f,_,_,hf,hp,_,he⟩ := realize_balls hn hM h h0
  exact ⟨f,hf,hp,fun t ht => (he t ht).2⟩

end Planar.PR