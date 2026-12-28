import PGMean
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PG
open Dimension NP KG KL.Plane OA OC LP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b w : Ω → ℝ} {e : E ≃L[ℝ] Space 2} {R : ℝ} {U : Dual 2 → ℝ}
open LD NJ LY OD
variable {G : Profile₂} {X A : Set (Space 2)} {z x : Space 2}
  {M : LP.Data (σ 2)} {b₀ : Dir 2 → ℝ}
open JS LU JGTV ND Ref LK NA
variable {s u v : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b' : ℕ → Space 2}
  {hk : PR.Solid X} {hz : z∈interior X}

theorem meas_ang (M : LP.Data μ) (e : E ≃L[ℝ] Space 2) (h : Continuous U) :
    AEStronglyMeasurable (angular M e U) μ := by
  have hc : Continuous (form e) := by unfold form; fun_prop
  have hu := (h.comp hc).measurable
  exact (((M.ir.aestronglyMeasurable.mul_const _).add
    (M.il.aestronglyMeasurable.mul_const _)).add
    ((hu.comp (M.U.meas.neg.prodMk measurable_const)).aestronglyMeasurable.mul
      M.U.mass.aestronglyMeasurable)).add
    ((hu.comp (M.D.meas.neg.prodMk measurable_const)).aestronglyMeasurable.mul
      M.D.mass.aestronglyMeasurable)

theorem bounded (h : Continuous U) (hu : Hom U) :
    ∃ D, ∀ p, |U p|≤D*supVal LH.disk p := by
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:Dual 2) 1).exists_bound_of_continuousOn h.continuousOn
  refine ⟨|D|,fun p => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (disk_bound p) (abs_nonneg _))
  by_cases hp : p=0
  · have hz := hu 0 2 (by norm_num)
    rw [smul_zero] at hz
    have he : U 0=0 := by linarith
    simp [hp,he]
  have hn := norm_pos_iff.mpr hp
  have hh := hD (‖p‖⁻¹ • p) (by
    rw [mem_closedBall,dist_zero_right]
    exact (norm_smul_le (‖p‖⁻¹:ℝ) p).trans (by
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']))
  rw [hu _ _ (inv_pos.mpr hn),Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hn),
    inv_mul_eq_div,div_le_iff₀ hn] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hn.le)

theorem integrable (G : Profile₂) (h : Continuous U) (hu : Hom U) :
    Integrable (density G U) (σ 2) := by
  obtain ⟨e,_⟩ := coordinates₂
  obtain ⟨M,hc⟩ := representation G e
  obtain ⟨D,hD⟩ := bounded h hu
  have hw : Weight (σ 2) (fun _ => 1) 1 :=
    ⟨aestronglyMeasurable_const,Eventually.of_forall fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have hi := M.int (LH.disk_body.pre e)
  refine Integrable.congr ?_ (hc U hu)
  refine (hi.const_mul D).mono' (meas_ang M e h) ?_
  simpa only [act,one_mul] using majorant (M:=M) (e:=e) hw hD
end Planar.PG
