import JPTheorem
import JMTransfer

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JM
open QP
variable {n : ℕ} {ν : Measure (Vec n)} {p : Vec n → ℝ} {x y : Vec n} {t u : ℝ}

open QB JP
variable {β : ℝ} {P : Measure SeqR} {q : Family}

theorem prefixes (g : Series P q) :
    ∃ f : ∀ n, Dimension.Space n → ℝ, ∀ n : ℕ, ND.Law 0 (f n) ∧
      marginal P n = (Dimension.sampling (f n)).map (fun x i => x i) ∧
      varN P q n = BL.variance (f n) ∧
      laws P q n = (Dimension.sampling (f n)).map (QC.standardized (f n)) ∧
      (∀ t, (laws P q n).real (Iic t) = QC.cdf (f n) t) ∧
      distance (marginal P n) (q n) = QC.kol (f n) := by
  letI := g.prob
  letI (n : ℕ) : IsProbabilityMeasure (marginal P n) :=
    isProbabilityMeasure_map (pre_meas n).aemeasurable
  exact Classical.axiomOfChoice (fun n => transfer (g.density n))

theorem positive (g : Series P q)
    (hv : Tendsto (fun n => varN P q n / n) atTop (𝓝 1)) :
    Tendsto (fun n => distance (marginal P n) (q n)) atTop (𝓝 0) := by
  obtain ⟨f,hf⟩ := prefixes g
  have hv' : Tendsto (fun n => BL.variance (f n) / n) atTop (𝓝 1) :=
    hv.congr' (Eventually.of_forall fun n => by rw [(hf n).2.2.1])
  exact (QC.normal_limit (N:=id) (f:=f) tendsto_id
    (Eventually.of_forall fun n => (hf n).1) hv').congr'
      (Eventually.of_forall fun n => (hf n).2.2.2.2.2.symm)

/-- One log-concave process for each ratio with compatible Euclidean
densities, uniform prefix control and the manuscript's explicit limit. -/
theorem process_example (hb : β ∈ Ioo (0:ℝ) 1) :
    ∃ (r : ℕ) (_ : Rate r β) (P : Measure SeqR) (q : Family) (g : Series P q)
        (f : ∀ n, Dimension.Space n → ℝ) (C : ℝ),
      P = path r β ∧ PL.LC P ∧
      (∀ m : ℕ, ∀ A : SeqR →L[ℝ] Vec m, Function.Surjective A → P.map A ≪ volume) ∧
      (∀ n, ND.Law 0 (f n) ∧ marginal P n = (Dimension.sampling (f n)).map (fun x i => x i) ∧
        varN P q n = BL.variance (f n) ∧
        laws P q n = (Dimension.sampling (f n)).map (QC.standardized (f n))) ∧
      0 < C ∧ (∀ n, 0 < n → 0 < BL.variance (f n) ∧
        |BL.variance (f n) - β*n| ≤ C * Real.sqrt n) ∧
      Tendsto (fun n => BL.variance (f n) / n) atTop (𝓝 β) ∧
      StrictMono (endAt r) ∧ (∀ j, 0 < endAt r j ∧ BL.variance (f (endAt r j)) = β*endAt r j) ∧
      Tendsto (g.normalized ∘ endAt r) atTop (𝓝 (asProb (limit r β) lim_prob)) ∧
      (∀ m s : ℝ, limit r β ≠ QE.normal.map (fun x => m+s*x)) ∧
      ¬Tendsto g.normalized atTop (𝓝 (asProb QE.normal QE.normal_prob)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ < QC.kol (f (endAt r j))) ∧
      ¬Tendsto (fun n => thirdN P q n / (Real.sqrt n)^3) atTop (𝓝 0) := by
  obtain ⟨r,h⟩ := exists_rate hb.1 hb.2
  obtain ⟨q,g,C,hl,_,ha,hC,hv,ht,hmono,he,hw,hn,_,hfail,⟨t,δ,hd,hgap⟩,_,_,_,hs⟩ := original h
  obtain ⟨f,hf⟩ := prefixes g
  have ve (n : ℕ) := (hf n).2.2.1
  refine ⟨r,h,path r β,q,g,f,C,rfl,hl,ha,fun n =>
    ⟨(hf n).1,(hf n).2.1,ve n,(hf n).2.2.2.1⟩,hC,fun n h' => by
      rw [← ve];exact ⟨g.positive n h',hv n h'⟩,
    ht.congr' (Eventually.of_forall fun n => by rw [ve]),hmono,
    fun j => ⟨(he j).1,(ve _).symm.trans (he j).2⟩,hw,hn,hfail,⟨δ,hd,?_⟩,hs⟩
  filter_upwards [hgap] with j hj
  rw [(hf _).2.2.2.2.1 t] at hj
  exact (lt_sub_iff_add_lt'.mpr hj).trans_le ((le_abs_self _).trans
    (QC.kol_ge (hf _).1 t))

end Planar.JM
