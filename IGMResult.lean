import IGMMin
import IDEDual
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IGM
open Dimension ND NP NJ OP OQ BL HG QC YH IDE
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {s b c : ℝ} {x : Space n} {C D : Set (Dir n)}

def Balanced (s : ℝ) (K : Set (Space n)) (F : Dir n → ℝ) (C : Set (Dir n))
    (b : ℝ) (x : Space n) (c : ℝ) :=
  Balance n s c (YJ.posMass K F b x)
    (YJ.minus ((σ n).restrict Cᶜ) (YJ.residual K F b x))
    (contactMass (σ n) C (YJ.residual K F b x))

theorem classification (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hC : MeasurableSet C) (hc : c∈Ioo (-1:ℝ) 1) (hb : Balanced s K F C b x c)
    {B V : Dir n → ℝ} (ht : Trial n s (σ n) C (YJ.residual K F b x) B V) :
    joint s K F C ≤ IDE.loss n s (σ n) (YJ.residual K F b x) B V ∧
      (IDE.loss n s (σ n) (YJ.residual K F b x) B V = joint s K F C ↔
       fit s K F C b x = joint s K F C ∧
       ∀ᵐ ω ∂σ n, B ω=alpha n s c C (YJ.residual K F b x) ω ∧
         V ω=gamma n s c C (YJ.residual K F b x) ω) := by
  obtain ⟨he,hi⟩ := IDE.exact hn hs hc (YJ.residual_int h b x) hC hb ht
  have hl := joint_le h hn hs hC b x
  refine ⟨hl.trans he,⟨fun hu => ?_,fun ⟨ht,hw⟩ => (hi.mpr hw).trans ht⟩⟩
  have hm := le_antisymm (he.trans_eq hu) hl
  exact ⟨hm,hi.mp (hu.trans hm.symm)⟩

theorem realize [Nontrivial (Space n)] (h : Motion K S H d F) (hn : 1<n)
    (hs : 0<1+(n:ℝ)*s) (hC : MeasurableSet C) :
    ∃ b x c B V, c∈Ioo (-1:ℝ) 1 ∧ Balanced s K F C b x c ∧
      Trial n s (σ n) C (YJ.residual K F b x) B V ∧
      IDE.loss n s (σ n) (YJ.residual K F b x) B V = joint s K F C := by
  obtain ⟨b,x,hx⟩ := attained h hn hs hC
  obtain ⟨c,hc,he⟩ := balance_exists hn hs (YJ.plus_nn (σ n) (YJ.residual K F b x))
    (YJ.minus_nn ((σ n).restrict Cᶜ) (YJ.residual K F b x))
    (YJ.minus_nn ((σ n).restrict C) (YJ.residual K F b x))
  have ht := calibrated hn hs hc (YJ.residual_int h b x) hC he
  exact ⟨b,x,c,_,_,hc,he,ht,(classification h hn hs hC hc he ht).2.mpr
    ⟨hx,Eventually.of_forall fun _ => ⟨rfl,rfl⟩⟩⟩
end Planar.IGM