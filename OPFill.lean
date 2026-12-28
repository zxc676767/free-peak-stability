import OPAffine
import OPFace
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}


theorem shift_zone (hc : Convex ℝ F) (hp : HG.foot Y F)
    (hx : x∈F) (hy : y∈F) : ∃ u, ∃ r>0, ∀ b∈ball u (r/4), ∀ t : ℝ,
      ‖t • (x-y)‖ < r/4 → Y (b+t • (x-y)) = Y b + t • (x-y) := by
  obtain ⟨u,hu,r,hr,h⟩ := flat_ball hc ⟨x,hx⟩
  refine ⟨u,r,hr,?_⟩
  intro b hb t ht
  have hf : ‖Y b-u‖ ≤ ‖b-u‖ := by
    rw [norm_sub_rev]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (foot_pyth hp hu b))
  rw [mem_ball,dist_eq_norm] at hb
  have hm (s : ℝ) (hs : ‖s • (x-y)‖ < r/4) : Y b + s • (x-y)∈F := by
    apply h _ (shift_span (hp b).1 hx hy s)
    rw [dist_eq_norm,add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt (by linarith only [hf,hb,hs,hr])
  apply shift_foot hp _ (hm t ht)
  rw [sub_eq_add_neg,← neg_smul]
  apply hm
  rwa [neg_smul,norm_neg]

def stepSize (i : ℕ) := 1/((i:ℝ)+1)
def clock (i : ℕ) := (1+stepSize i)⁻¹

theorem clock_mem (i : ℕ) : clock i ∈ Ioo (0:ℝ) 1 := by
  have ht : 0 < stepSize i := by unfold stepSize;positivity
  exact ⟨inv_pos.mpr (by positivity),inv_lt_one_of_one_lt₀ (by linarith only [ht])⟩

theorem clock_eq (i : ℕ) : clock i * stepSize i = 1-clock i := by
  have ht : 0 < stepSize i := by unfold stepSize;positivity
  unfold clock
  field_simp

theorem meet (i : ℕ) (a : ℝ) (x y z : Space n) :
    line (a • x) z (clock i) =
      line (a • y) (z+(stepSize i*a) • (x-y)) (clock i) := by
  have he (u v : Space n) : line u v (clock i) = (1-clock i) • u + clock i • v := by
    rw [line,sub_smul,one_smul,smul_sub]
    abel
  rw [he,he,smul_add,smul_smul (clock i),← mul_assoc,clock_eq,smul_sub,
    smul_smul,smul_smul]
  abel

/-- Two points of the same homothetic support face can be moved to the
same point using parameters in any prescribed full-measure sets. -/
theorem fill (hc : Convex ℝ F) (hp : HG.foot Y F) (hx : x∈F) (hy : y∈F)
    (a : ℝ) {W : Space n → ℝ}
    (h₁ : ∀ i, ∀ᵐ b ∂volume, W (a • x) = W (line (a • x) (Y b) (clock i)))
    (h₂ : ∀ i, ∀ᵐ b ∂volume, W (a • y) = W (line (a • y) (Y b) (clock i))) :
    W (a • x)=W (a • y) := by
  obtain ⟨u,r,hr,hu⟩ := shift_zone hc hp hx hy
  have ht : Tendsto (fun i => ‖(stepSize i*a) • (x-y)‖) atTop (𝓝 0) := by
    simpa [stepSize] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const a).smul
        (tendsto_const_nhds (x:=x-y))).norm
  obtain ⟨i,hi⟩ := (ht.eventually_lt_const (by positivity : (0:ℝ)<r/4)).exists
  let d := (stepSize i*a) • (x-y)
  have h₂' := (measurePreserving_add_right volume d).quasiMeasurePreserving.ae (h₂ i)
  let U := ball u (r/4)
  haveI : NeZero (volume.restrict U) :=
    ⟨fun hh => (measure_ball_pos volume u (by positivity : 0<r/4)).ne'
      (by rw [← Measure.restrict_apply_univ (μ:=volume) (s:=U),hh];rfl)⟩
  obtain ⟨b,hb,hb₁,hb₂⟩ := ((ae_restrict_mem (μ:=volume) (s:=U) measurableSet_ball).and
    (ae_restrict_of_ae ((h₁ i).and h₂'))).exists
  change W (a • y) = W (line (a • y) (Y (b+d)) (clock i)) at hb₂
  rw [show Y (b+d) = Y b + d from hu b hb _ hi] at hb₂
  rw [hb₁,meet]
  exact hb₂.symm

end Planar.OP
