import OKGamma
import NKResult

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

attribute [local instance] LB.unit_prob
variable {F L : ℝ → ℝ}

theorem choose_tilt (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c) :
    ∃ m, 0<m ∧ NK.price s m ≤ FG.objective F L c ∧ 1<L (-c)/F c := by
  letI := ν_prob hs
  have hcn := peak_nonpos hs hq hp
  have hi := interval_left hs hq hp
  have heq := (at_peak hs (left hs) hq hp).2.1
  have h₁ := (fit hs hq (at_peak hs (left hs) hq hp)).2.1
  obtain ⟨⟨_,hf⟩,⟨_,hl⟩⟩ := hq
  have h0 : (0:ℝ)∈Ioo (-1:ℝ) 1 := by norm_num
  have hz := HP.quantile_pos hf h0
  have hg : F 0 < other F L 0 := by
    rw [other,neg_zero]
    apply (Real.lt_sqrt hz.le).mpr
    rw [sq]
    exact mul_lt_mul_of_pos_left (strict_tilt hs hf hl) hz
  have hle : F 0 ≤ FG.objective F L c :=
    (show F 0 ≤ min (F 0) (other F L 0) from le_min le_rfl hg.le).trans
      (hp.2.2 (Ioo_subset_Icc_self h0))
  obtain ⟨q,hq,he⟩ := median_cost hf
  refine ⟨q/((1+2*s)/2),div_pos hq (by positivity),?_,?_⟩
  · rw [NK.price,← ν_integral]
    have hm : (fun t => |1-T s t/(q/((1+2*s)/2))|) =
        fun t => |1-Z s t/q| := by
      ext t
      rw [div_div_eq_mul_div,Z,mul_comm (T s t)]
    rwa [hm,he]
  rcases hcn.eq_or_lt with rfl|hn
  · rw [neg_zero]
    exact (one_lt_div hz).mpr (strict_tilt hs hf hl)
  have hx := median_side hf (Z_meas s) ((Z_pos hs).mono fun _ h => h.le) (Z_atomless hs 1)
    (left hs).1 h0 (FG.neg_mem (Ioo_subset_Icc_self hp.1)) le_rfl (neg_pos.mpr hn)
  exact lt_of_lt_of_le ((one_lt_div h₁).mpr (hx.trans_le (hle.trans_eq heq))) (hi.1.trans hi.2)

/-- The anchored member realizes the optimized planar value. Its companion
has exactly the same peak, deficit and all mixed-area observations,
but is separated below the optimized value at square-root scale. -/
theorem optimizer_separation (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c) :
    let u := L (-c)/F c
    let k := (1+2*s)/2 * FG.objective F L c
    1<u ∧ Tendsto (ratio s u) (𝓝[>] 0) (𝓝 k) ∧
    ∃ m, 0<m ∧ ∀ r, k/V₀ u < r → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      let f := lawFn s u (chooseγ s u ε)
      let g := NK.shiftLaw s u (NK.shiftC s u ε) m
      Law s f ∧ Law s g ∧ V.errorV s f=ε ∧ V.errorV s g=ε ∧ NK.Observations s f g ∧
        FP.dist s g/Real.sqrt ε < r := by
  intro u k
  obtain ⟨m,hm,hh,h₁⟩ := choose_tilt hs hq hp
  have hu : 0<u := zero_lt_one.trans h₁
  have hi := interval_left hs hq hp
  refine ⟨h₁,(classify hs hq hp hu).mpr ⟨hi.1.trans hi.2,le_rfl⟩,m,hm,?_⟩
  intro r hr
  have hs' : (1+2*s)/2 * (NK.price s m/V₀ u) < r := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
      (vol_pos hu).le).trans_lt hr
  have ht := (NK.shiftC_limit hs hu).eventually (NK.upper_limit hs hu hm hs')
  filter_upwards [ht,under_budget hs hu] with ε h₂ he
  have hC : 0<NK.shiftC s u ε := div_pos he.2.1 (by positivity)
  obtain ⟨hg,hobs⟩ := NK.tandem hs hu hm hC
  rw [show (1+u)*NK.shiftC s u ε=chooseγ s u ε from mul_div_cancel₀ _ (by positivity)] at hobs
  have hg' := hobs.variance.symm.trans he.2.2.2
  rw [hg'] at h₂
  exact ⟨(normalized hs hu he.2.1.le).1,hg,he.2.2.2,hg',hobs,h₂⟩

end Planar.OK
