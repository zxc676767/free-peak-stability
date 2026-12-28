import QPSequence

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


abbrev marginal (P : Measure SeqR) (n : ℕ) := P.map (pre n)
def info (p : Vec n → ℝ) (x : Vec n) := -Real.log (p x)
def entropy (ν : Measure (Vec n)) (p : Vec n → ℝ) := ∫ x, info p x ∂ν
def centered (ν : Measure (Vec n)) (p : Vec n → ℝ) (x : Vec n) := info p x - entropy ν p
def variance (ν : Measure (Vec n)) (p : Vec n → ℝ) := ∫ x, centered ν p x ^ 2 ∂ν
def thirdMoment (ν : Measure (Vec n)) (p : Vec n → ℝ) := ∫ x, centered ν p x ^ 3 ∂ν
def std (ν : Measure (Vec n)) (p : Vec n → ℝ) (x : Vec n) :=
  centered ν p x / Real.sqrt (variance ν p)
def stdLaw (ν : Measure (Vec n)) (p : Vec n → ℝ) := ν.map (std ν p)

structure Density (ν : Measure (Vec n)) (p : Vec n → ℝ) : Prop where
  meas : Measurable p
  nn : ∀ x, 0 ≤ p x
  shape : ConcaveOn ℝ {x | 0 < p x} (fun x => Real.log (p x))
  law : ν = volume.withDensity (fun x => ENNReal.ofReal (p x))
  pos : ∀ᵐ x ∂ν, 0 < p x
  finite : Integrable (info p) ν
  second : Integrable (fun x => centered ν p x ^ 2) ν
  third : Integrable (fun x => centered ν p x ^ 3) ν

variable {F' : Vec n → Vec n} {U' p : Vec n → ℝ} {P : Measure (Vec n)}

theorem Density.std_meas (h : Density P p) : Measurable (std P p) :=
  (h.meas.log.neg.sub measurable_const).div_const _

theorem Density.prob [IsProbabilityMeasure P] (h : Density P p) :
    IsProbabilityMeasure (stdLaw P p) := isProbabilityMeasure_map h.std_meas.aemeasurable

theorem Prefix.mp (h : Prefix r β n F' U' v a) :
    MeasurePreserving F' (raw n) (marginal (process r β) n) := by
  refine ⟨h.spec.meas,?_⟩
  rw [marginal,process,Measure.map_map (pre_meas n) (output_meas r β),
    show pre n ∘ output r β = F' ∘ pre n from funext h.consistent,
    ← Measure.map_map h.spec.meas (pre_meas n),(pre_mp n).map_eq]

theorem transport {f : Vec n → ℝ} (hf : Measurable f) (hm : MeasurePreserving F' (raw n) P)
    (hi : Integrable U' (raw n)) (he : ∀ᵐ x ∂raw n, f (F' x) = U' x) :
    Integrable f P ∧ (∫ y, f y ∂P) = ∫ x, U' x ∂raw n := by
  refine ⟨(hm.integrable_comp hf.aestronglyMeasurable).mp (hi.congr (EventuallyEq.symm he)),?_⟩
  rw [← hm.map_eq,integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae he

end Planar.QP
