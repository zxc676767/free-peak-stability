import JMRegular
import JZTransfer
import QCRate
import JHFiniteExample

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JM
open QP
variable {n : ℕ} {ν : Measure (Vec n)} {p : Vec n → ℝ} {x y : Vec n} {t u : ℝ}

variable {β : ℝ}

def distance (ν : Measure (Vec n)) (p : Vec n → ℝ) :=
  ⨆ t : ℝ, |(stdLaw ν p).real (Iic t) - QC.Phi t|

theorem transfer [IsProbabilityMeasure ν] (h : Density ν p) :
    ∃ f : Dimension.Space n → ℝ, ND.Law 0 f ∧
      ν = (Dimension.sampling f).map (fun x i => x i) ∧ variance ν p = BL.variance f ∧
      stdLaw ν p = (Dimension.sampling f).map (QC.standardized f) ∧
      (∀ t, (stdLaw ν p).real (Iic t) = QC.cdf f t) ∧ distance ν p = QC.kol f := by
  obtain ⟨q,hq,hc,_,hv,_,he⟩ := representative h
  unfold distance
  rw [hv,he]
  exact JZ.transfer_law hq hc

theorem quantitative [IsProbabilityMeasure ν] (hn : 0 < n) (h : Density ν p)
    (hv : 0 < variance ν p) :
    distance ν p ≤ (7+9/Real.sqrt (2*Real.pi)) *
      (1/Real.sqrt (n:ℝ)+(1-variance ν p/n)^((1:ℝ)/3)) := by
  obtain ⟨f,hf,_,he,_,_,hk⟩ := transfer h
  rw [hk,he]
  exact QC.explicit_threshold hn hf (he ▸ hv)

theorem finite (hb : β ∈ Ioo (0:ℝ) 1) :
    ∃ l r, l < r ∧ 0 < 1-QC.Phi (JH.B l r β) ∧
    ∀ᶠ n : ℕ in atTop, ∃ t ∈ Icc l r, 0 < JH.cut n t ∧
      ∃ f : Dimension.Space n → ℝ, ND.Law 0 f ∧
        JH.below n t = (Dimension.sampling f).map (fun x i => x i) ∧
        BL.variance f = β*n ∧ QC.cdf f (JH.B l r β) = 1 ∧
        1-QC.Phi (JH.B l r β) ≤ QC.kol f := by
  obtain ⟨l,r,hl,_,_,hd,ht⟩ := JH.finite_example hb
  refine ⟨l,r,hl,hd,?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨t,hc,hp,_,hν,h,hv,_,he⟩ := hn
  letI := hν
  obtain ⟨f,hf,hm,hv',_,hcdf,_⟩ := transfer h
  have h₀ := (hcdf (JH.B l r β)).symm.trans he
  refine ⟨t,hc,hp,f,hf,hm,hv'.symm.trans hv,h₀,?_⟩
  have hk := QC.kol_ge hf (JH.B l r β)
  rwa [h₀,abs_of_pos hd] at hk

end Planar.JM
