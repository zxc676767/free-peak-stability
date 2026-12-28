import JBImage

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JB
open QP
variable {n : ℕ} {ν : Measure (Vec n)} {p : Vec n → ℝ} {x y : Vec n} {t u : ℝ}
open JD Metric
variable {P : Measure SeqR} {T : SeqR →L[ℝ] Vec n} {a b r : ℝ}

open JP Dimension
variable {β : ℝ}

/-- The three parts of Theorem 7.1 with the conditioned-simplex examples.
The measure on the countable product is fixed before the prefix length. -/
theorem threshold :
    (∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ, ND.Law 0 f → 0 < BL.variance f →
      QC.kol f ≤ (7+9/Real.sqrt (2*Real.pi)) *
        (1/Real.sqrt (n:ℝ)+(1-BL.variance f/n)^((1:ℝ)/3))) ∧
    (∀ β ∈ Ioo (0:ℝ) 1, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∃ f : Space n → ℝ,
        ND.Law 0 f ∧ BL.variance f = β*n ∧ c ≤ QC.kol f) ∧
    (∀ β ∈ Ioo (0:ℝ) 1, ∃ (r : ℕ) (_ : QB.Rate r β) (q : Family)
      (g : Series (path r β) q) (C : ℝ),
      PL.LC (path r β) ∧
      (∀ m : ℕ, ∀ ι : Fin m ↪ ℕ, HasDensity ((path r β).map (fun x i => x (ι i)))) ∧
      (∀ m : ℕ, ∀ A : SeqR →L[ℝ] Vec m, Function.Surjective A →
        (path r β).map A ≪ volume ∧ HasDensity ((path r β).map A)) ∧
      0 < C ∧ (∀ n, 0 < n → |varN (path r β) q n - β*n| ≤ C*Real.sqrt n) ∧
      Tendsto (fun n => varN (path r β) q n / n) atTop (𝓝 β) ∧
      StrictMono (endAt r) ∧
      (∀ j, 0 < endAt r j ∧ varN (path r β) q (endAt r j) = β*endAt r j) ∧
      Tendsto (g.normalized ∘ endAt r) atTop (𝓝 (asProb (limit r β) lim_prob)) ∧
      (∀ m s : ℝ, limit r β ≠ QE.normal.map (fun x => m+s*x)) ∧
      ¬Tendsto g.normalized atTop (𝓝 (asProb QE.normal QE.normal_prob)) ∧
      ¬Tendsto (fun n => thirdN (path r β) q n / (Real.sqrt n)^3) atTop (𝓝 0)) := by
  refine ⟨fun _ hn _ hf hv => QC.explicit_threshold hn hf hv,?_,?_⟩
  · intro β hβ
    obtain ⟨l,r,_,hd,ht⟩ := JM.finite hβ
    refine ⟨_,hd,?_⟩
    filter_upwards [ht] with n hn
    obtain ⟨_,_,_,f,hf,_,hv,_,hk⟩ := hn
    exact ⟨f,hf,hv,hk⟩
  intro β hβ
  obtain ⟨r,h⟩ := QB.exists_rate hβ.1 hβ.2
  obtain ⟨q,g,C,hl,_,ha,hC,hv,ht,hm,he,hw,hn,_,hf,_,_,_,_,hs⟩ := original h
  exact ⟨r,h,q,g,C,hl,fun _ ι => coordinate_projection g ι,
    fun m A hh => ⟨ha m A hh,linear_projection g A hh⟩,hC,hv,ht,hm,he,hw,hn,hf,hs⟩

end Planar.JB
