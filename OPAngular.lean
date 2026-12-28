import OPPolar
import OPPhysical
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}
open NJ
local notation "Ipos" => Ioi (0:ℝ)
variable {ω : Dir n}

theorem dir_nz (ω : Dir n) : ω.1≠0 :=
  norm_pos_iff.mp (by simpa only [norm_eq_of_mem_sphere] using (zero_lt_one : (0:ℝ)<1))

local notation "J" => Ioc (1/2:ℝ) 1

theorem rescale {Q : ℝ → Prop} (hr : 0<r)
    (h : ∀ᵐ t ∂volume.restrict Ipos, Q t) :
    ∀ᵐ a ∂volume.restrict J, Q (r*a) := by
  rw [ae_restrict_iff' measurableSet_Ioi] at h
  have h' : ∀ᵐ a ∂volume, r*a∈Ipos → Q (r*a) := by
    rw [ae_iff]
    change volume ((r * ·) ⁻¹' {t | ¬ (t∈Ipos → Q t)})=0
    rw [Real.volume_preimage_mul_left hr.ne',ae_iff.mp h,mul_zero]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae h'] with a ha hq
  exact hq (mul_pos hr ((by norm_num : (0:ℝ)<1/2).trans ha.1))

def point (K : Set (Space n)) (ω : Dir n) (a : ℝ) := (reach K ω.1*a) • ω.1

theorem point_spec (hk : PR.Solid K) (h₀ : 0∈interior K) (ha : t∈J) :
    point K ω t∈shell K ∧ gauge K (point K ω t)=t := by
  have ht := mul_pos (ray hk h₀ (dir_nz ω)).1 ((by norm_num : (0:ℝ)<1/2).trans ha.1)
  have he : gauge K (point K ω t)=t := by
    rw [point,gauge_smul_of_nonneg ht.le,smul_eq_mul,mul_right_comm,reach,
      inv_mul_cancel₀ (gauge_good hk h₀ (dir_nz ω)).ne',one_mul]
  refine ⟨⟨hk.compact.isClosed.closure_subset ?_,ha.1.le.trans_eq he.symm⟩,he⟩
  exact (gauge_le_one_iff_mem_closure hk.convex
    (mem_interior_iff_mem_nhds.mp h₀)).mp (he.trans_le ha.2)

theorem angular_fibre [Nontrivial (Space n)] {W : Space n → ℝ} {U : Dir n → ℝ}
    {N : Dir n → Dual n}
    (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hP : N ∘ dir =ᵐ[volume] P) (hW : U ∘ dir =ᵐ[volume] W)
    (hf : ∃ T : Set (Space n), (∀ᵐ x ∂volume.restrict (shell K), x∈T) ∧
      ∀ x∈T, ∀ y∈T, P x=P y → gauge K x=gauge K y → W x=W y) :
    ∃ S : Set (Dir n), (∀ᵐ ω ∂σ n, ω∈S) ∧
      ∀ ω∈S, ∀ η∈S, N ω=N η → U ω=U η := by
  obtain ⟨T,hT,hh⟩ := hf
  rw [ae_restrict_iff' (shell_compact hk h₀).measurableSet] at hT
  let G := fun ω a => point K ω a ∈ T ∧ N ω=P (point K ω a) ∧ U ω=W (point K ω a)
  refine ⟨{ω | ∀ᵐ a ∂volume.restrict J, G ω a},?_,?_⟩
  · filter_upwards [from_space (hT.and (hP.and hW))] with ω hω
    filter_upwards [rescale (ray hk h₀ (dir_nz ω)).1 hω,
      ae_restrict_mem measurableSet_Ioc] with a ha ha'
    have ht := mul_pos (ray hk h₀ (dir_nz ω)).1 ((by norm_num : (0:ℝ)<1/2).trans ha'.1)
    simp only [Function.comp_apply,dir_smul ω ht] at ha
    exact ⟨ha.1 (point_spec hk h₀ ha').1,ha.2⟩
  intro ω hω η hη he
  haveI : NeZero (volume.restrict J) := by
    constructor
    intro hz
    have hm : volume J = 0 := by rw [← Measure.restrict_apply_univ,hz];rfl
    rw [Real.volume_Ioc,ENNReal.ofReal_eq_zero] at hm
    norm_num at hm
  obtain ⟨a,ha,hx,hy⟩ := ((ae_restrict_mem (μ:=volume) (s:=J) measurableSet_Ioc).and
    (Eventually.and hω hη)).exists
  exact hx.2.2.trans ((hh _ hx.1 _ hy.1 (hx.2.1.symm.trans (he.trans hy.2.1))
    ((point_spec hk h₀ ha).2.trans (point_spec hk h₀ ha).2.symm)).trans hy.2.2.symm)

end Planar.OP
