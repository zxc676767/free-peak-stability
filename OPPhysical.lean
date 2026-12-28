import OPFibre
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

def Unique (K : Set (Space n)) (x : Space n) (p : Dual n) :=
  Touch K x p ∧ ∀ q, Touch K x q → q=p

theorem normal_flow (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hP : Measurable P) (hg : ∀ᵐ x ∂volume.restrict (shell K), Unique K x (P x))
    (b : Space n) (ht : 0≤t) (ht' : t<1) :
    Plan (volume.restrict (shell K)) (domain (shell K) t) id
      (flow (choice hk P b) t) ∧
    (∀ᵐ x ∂volume.restrict (shell K), P x=P (flow (choice hk P b) t x)) := by
  let μ := volume.restrict (shell K)
  let U := {x | Unique K x (P x)}
  let G := (toMeasurable μ Uᶜ)ᶜ
  have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hm := (shell_compact hk h₀).measurableSet
  have hS := hG.inter hm
  have hs : G ∩ shell K ⊆ U := fun _ hx =>
    not_not.mp (fun hh => hx.1 (subset_toMeasurable μ Uᶜ hh))
  have hν : volume.restrict (G ∩ shell K)=μ := by
    rw [← Measure.restrict_restrict hG]
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    change μ Gᶜ=0
    rw [show Gᶜ = toMeasurable μ Uᶜ from compl_compl _,measure_toMeasurable]
    exact ae_iff.mp hg
  have hu : Plan μ (domain (shell K) t) id (flow (choice hk P b) t) := by
    rw [← hν]
    refine foot_plan hk hS hP (fun _ hx _ hy =>
      touch_mono hk h₀ (hs hx).1 (hs hy).1) b ht ht' hm ?_
    intro s hs'
    filter_upwards [ae_restrict_mem hS] with x hx
    exact shell_line hk h₀ hx.2 (hs hx).1 (foot_spec hk _ b).1 hs'.1 (hs'.2.trans ht'.le)
  refine ⟨hu,?_⟩
  have ha : ∀ᵐ x ∂domain (shell K) t, Unique K x (P x) := Measure.ae_smul_measure hg _
  filter_upwards [hg,hu.apply_last ha] with x hx hy
  exact (hx.2 _ (back_contact hk h₀ hx.1 (foot_spec hk _ b).1 ht ht' hy.1)).symm

variable {A B C : ℕ → Set (Space n)} {δ : ℕ → ℝ} {Q : ℕ → Space n → Dual n}

theorem physical (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hP : Measurable P) (hW : Measurable W)
    (hU : ∀ᵐ x ∂volume.restrict (shell K), Unique K x (P x))
    (hr : 0<r) (hR : 0<R) (hD : 0≤D) (hK : K ⊆ closedBall 0 R)
    (hδ : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hp : ∀ j, Pair (A j) (B j) (C j))
    (hb : ∀ j, closedBall 0 r ⊆ C j)
    (h₁ : ∀ j, A j ⊆ closedBall 0 R) (h₂ : ∀ j, B j ⊆ closedBall 0 R)
    (hm : ∀ j, AEMeasurable (Q j) (volume.restrict (shell K)))
    (hu : ∀ j, ∀ᵐ x ∂volume.restrict (shell K), Touch (C j) x (Q j x))
    (hg : ∀ᵐ x ∂volume.restrict (shell K), Tendsto (fun j => Q j x) atTop (𝓝 (P x)))
    (he : ∀ j, (∫ x in shell K, loss (A j) (B j) (C j) x) ≤ D*(δ j)^2)
    (hw : IntegrableOn W (shell K))
    (hv : Tendsto (fun j => ∫ x in shell K, |speed (A j) (δ j) (Q j) x-W x|)
      atTop (𝓝 0)) :
    ∃ T : Set (Space n), (∀ᵐ x ∂volume.restrict (shell K), x∈T) ∧
      ∀ x∈T, ∀ y∈T, P x=P y → gauge K x=gauge K y → W x=W y := by
  obtain ⟨a,ha,ha'⟩ := shell_lower hk h₀
  haveI : IsFiniteMeasure (volume.restrict (shell K)) :=
    isFiniteMeasure_restrict.mpr (shell_compact hk h₀).measure_lt_top.ne
  refine fibre hk h₀ hP hW (hU.mono fun _ h => h.1) ?_
  intro b i
  have hi := clock_mem i
  obtain ⟨hplan,heq⟩ := normal_flow hk h₀ hP hU b hi.1.le hi.2
  let c := ENNReal.ofReal (((1-clock i)^n)⁻¹)
  haveI : IsFiniteMeasure (domain (shell K) (clock i)) :=
    ⟨by rw [domain,Measure.smul_apply,smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine invariant hplan hr hR ha (mul_nonneg (ENNReal.toReal_nonneg (a:=c)) hD)
    (Measure.ae_smul_measure ?_ _) hδ ht hp hb h₁ h₂ ?_
    (fun j => Measure.ae_smul_measure (hu j) _) (Measure.ae_smul_measure hg _) ?_
    (Integrable.smul_measure hw ENNReal.ofReal_ne_top) ?_ heq
  · filter_upwards [ae_restrict_mem (shell_compact hk h₀).measurableSet] with x hx
    exact ⟨ha' _ hx,mem_closedBall_zero_iff.mp (hK hx.1)⟩
  · intro j
    exact ⟨_,(hm j).measurable_mk,Measure.ae_smul_measure (hm j).ae_eq_mk _⟩
  · intro j
    rw [domain,integral_smul_measure,smul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (he j) ENNReal.toReal_nonneg
  simpa only [domain,integral_smul_measure,smul_eq_mul,mul_zero,c] using hv.const_mul c.toReal

end Planar.OP
