import OPFill
import OPDomain
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}

variable {W : Space n → ℝ}

theorem face_ray (hk : PR.Solid K) (h₀ : 0∈interior K) (ht : Touch K x p) :
    reach K x • x ∈ face K p ∧ gauge K x • (reach K x • x) = x := by
  have h := (gauge_good hk h₀ ht.nz).ne'
  refine ⟨⟨(ray hk h₀ ht.nz).2,?_⟩,?_⟩
  · change p (reach K x • x)=supVal K p
    rw [map_smul,smul_eq_mul,ht.eq,ht.support,reach,inv_mul_cancel₀ h]
  rw [smul_smul,reach,mul_inv_cancel₀ h,one_smul]

/-- A single conull set on which values agree on every common homothetic face. -/
theorem fibre (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hP : Measurable P) (hW : Measurable W)
    (ht : ∀ᵐ x ∂volume.restrict (shell K), Touch K x (P x))
    (h : ∀ b i, ∀ᵐ x ∂volume.restrict (shell K),
      W x=W (flow (choice hk P b) (clock i) x)) :
    ∃ T : Set (Space n), (∀ᵐ x ∂volume.restrict (shell K), x∈T) ∧
      ∀ x∈T, ∀ y∈T, P x=P y → gauge K x=gauge K y → W x=W y := by
  haveI : IsFiniteMeasure (volume.restrict (shell K)) :=
    isFiniteMeasure_restrict.mpr (shell_compact hk h₀).measure_lt_top.ne
  let U := fun x => ∀ i, ∀ᵐ b ∂volume, W x=W (line x (foot hk (P x) b) (clock i))
  have hu : ∀ᵐ x ∂volume.restrict (shell K), U x := by
    refine ae_all_iff.mpr fun i => ?_
    refine (Measure.ae_ae_comm (p:=fun (b x : Space n) =>
      W x = W (line x (foot hk (P x) b) (clock i))) ?_).mp (Eventually.of_forall fun b => h b i)
    have hf := (foot_meas hk).comp ((hP.comp (measurable_snd (α:=Space n))).prodMk measurable_fst)
    exact measurableSet_eq_fun (hW.comp measurable_snd)
      (hW.comp (measurable_snd.add (measurable_const.smul (hf.sub measurable_snd))))
  refine ⟨{x | Touch K x (P x) ∧ U x},ht.and hu,?_⟩
  rintro x ⟨hx,hu⟩ y ⟨hy,hv⟩ he hg
  have hx' := face_ray hk h₀ hx
  have hy' := face_ray hk h₀ hy
  rw [← he,← hg] at hy'
  have hh := fill (face_convex hk (P x)) (foot_spec hk (P x)) hx'.1 hy'.1
    (gauge K x) (W:=W) (by rw [hx'.2];exact hu) (by rw [hy'.2,he];exact hv)
  rwa [hx'.2,hy'.2] at hh

end Planar.OP
