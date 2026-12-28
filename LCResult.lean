import LCWitness
import LGGlobal
import LEPrices
import KDSmall

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

variable {H : ℝ}

theorem GlobalBound.for_all_small (hs : 0<1+2*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hu : 0<u) (h : GlobalBound s c u H)
    (hH : 0<H) (hr : r<(1+2*s)/2*(u*H)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), r < FP.modulus 2 s ε / Real.sqrt ε := by
  filter_upwards [h.witness hs hc hu hH hr] with ε he
  obtain ⟨hf,hv,hd⟩ := he
  exact hd.trans_le (div_le_div_of_nonneg_right
    (HB.modulus_le (by decide) (adm hs) hf hv.le) (Real.sqrt_nonneg _))

theorem GlobalBound.liminf_lower (hs : 0<1+2*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hu : 0<u) (h : GlobalBound s c u H) (hH : 0<H) :
    (1+2*s)/2*(u*H) ≤ liminf (fun ε => FP.modulus 2 s ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) := by
  obtain ⟨C,_,hC⟩ := KD.plane (adm hs)
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), FP.modulus 2 s ε/Real.sqrt ε ≤ C :=
    (eventually_mem_nhdsWithin).mono fun ε he =>
      (div_le_iff₀ (Real.sqrt_pos.mpr he)).mpr (hC ε (show 0<ε from he).le)
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  exact le_liminf_of_le (isBoundedUnder_of_eventually_le ht).isCoboundedUnder_ge
    ((h.for_all_small hs hc hu hH hr).mono fun _ h' => h'.le)

/-- Every admissible tilt gives a genuine trapezoid family, parameterized
by its exact variance deficit, against the full free-peak comparison class. -/
theorem QData.trapezoid {F L : ℝ → ℝ} (hs : 0<1+2*s) (h : QData s F L)
    (hc : c∈Ioo (-1:ℝ) 1) :
    (1+2*s)/2 * FG.objective F L c ≤
      liminf (fun ε => FP.modulus 2 s ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) ∧
    ∃ u>0, ∀ r<(1+2*s)/2 * FG.objective F L c, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Law s (lawFn s u (chooseγ s u ε)) ∧
      V.errorV s (lawFn s u (chooseγ s u ε))=ε ∧
      r < FP.dist s (lawFn s u (chooseγ s u ε))/Real.sqrt ε := by
  obtain ⟨u,H,hu,hH,he,hp⟩ := prices hs h hc
  have hg := hp.global hs hc hu hH
  rw [← he]
  exact ⟨hg.liminf_lower hs hc hu hH,u,hu,fun _ hr => hg.witness hs hc hu hH hr⟩

/-- Lower half of the planar sharp coefficient, with the maximizing
quantile parameter, valid for the entire admissible range of s. -/
theorem planar_lower (hs : 0<1+2*s) :
    ∃ F L c, QData s F L ∧ c∈Ioo (-1:ℝ) 1 ∧ 0<FG.objective F L c ∧
      IsMaxOn (FG.objective F L) (Icc (-1:ℝ) 1) c ∧
      (1+2*s)/2 * FG.objective F L c ≤
        liminf (fun ε => FP.modulus 2 s ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) := by
  obtain ⟨F,L,h,c,⟨hc,hp,hm⟩,_⟩ := QData_exists hs
  exact ⟨F,L,c,h,hc,hp,hm,(h.trapezoid hs hc).1⟩

end Planar.LB
