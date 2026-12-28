import IDEProfile
import IDBInt
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDE
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e P Q Z : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R B V : Ω → ℝ} {C : Set Ω}

def value (n : ℕ) (s : ℝ) (μ : Measure Ω) (C : Set Ω) (R : Ω → ℝ) :=
  score n s (YJ.plus μ R) (YJ.minus (μ.restrict Cᶜ) R) (YJ.minus (μ.restrict C) R)

def Trial (n : ℕ) (s : ℝ) (μ : Measure Ω) (C : Set Ω) (R B V : Ω → ℝ) : Prop :=
  Integrable B μ ∧ Integrable V μ ∧ (∀ᵐ ω ∂μ, Allowed C ω (B ω) (V ω)) ∧
    (∫ ω, B ω+V ω-q n s*R ω ∂μ) = 0

def loss (n : ℕ) (s : ℝ) (μ : Measure Ω) (R B V : Ω → ℝ) :=
  ∫ ω, IDB.cost n s 0 (R ω) (B ω) (V ω) ∂μ

theorem parts (hR : Integrable R μ) (hC : MeasurableSet C) :
    Integrable (Npart C R) μ ∧ Integrable (Zpart C R) μ ∧
      (∫ ω, R ω ∂μ) = YJ.plus μ R-YJ.minus (μ.restrict Cᶜ) R-YJ.minus (μ.restrict C) R := by
  refine ⟨hR.neg.pos_part.indicator hC.compl,hR.neg.pos_part.indicator hC,?_⟩
  erw [←(YJ.parts hR).2,sub_sub,YJ.minus,YJ.minus,YJ.minus,add_comm,
    integral_add_compl hC hR.neg.pos_part]
  rfl

theorem charge_int (hR : Integrable R μ) (hC : MeasurableSet C) (n : ℕ) (s c : ℝ) :
    Integrable (charge n s c C R) μ ∧ (∫ ω, charge n s c C R ω ∂μ) =
      payoff n s c (YJ.plus μ R) (YJ.minus (μ.restrict Cᶜ) R) (YJ.minus (μ.restrict C) R) := by
  obtain ⟨hN,hZ,_⟩ := parts hR hC
  have h := (hR.pos_part.mul_const (price n s c)).add (hN.mul_const (price n s (-c)))
  refine ⟨h.add (hZ.mul_const _),?_⟩
  unfold charge payoff
  erw [integral_add h (hZ.mul_const _),integral_add (hR.pos_part.mul_const _) (hN.mul_const _)]
  simp only [integral_mul_const,Npart,Zpart,integral_indicator hC.compl,integral_indicator hC,
    YJ.plus,YJ.minus]


theorem calibrated (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hR : Integrable R μ) (hC : MeasurableSet C)
    (hb : Balance n s c (YJ.plus μ R) (YJ.minus (μ.restrict Cᶜ) R) (YJ.minus (μ.restrict C) R)) :
    Trial n s μ C R (alpha n s c C R) (gamma n s c C R) := by
  obtain ⟨hN,hZ,hI⟩ := parts hR hC
  have ha : Integrable (alpha n s c C R) μ := (hR.pos_part.mul_const _).sub (hN.mul_const _)
  have hg : Integrable (gamma n s c C R) μ := (hZ.mul_const _).neg
  refine ⟨ha,hg,Eventually.of_forall (admissible hn hs hc _ _),?_⟩
  erw [integral_sub (ha.add hg) (hR.const_mul _),integral_add ha hg,integral_const_mul,hI]
  unfold alpha gamma
  erw [integral_sub (hR.pos_part.mul_const _) (hN.mul_const _),integral_neg]
  unfold Balance YJ.plus YJ.minus at hb
  simp only [integral_mul_const,Npart,Zpart,integral_indicator hC.compl,integral_indicator hC,
    YJ.plus,YJ.minus]
  linarith only [hb]
end Planar.IDE