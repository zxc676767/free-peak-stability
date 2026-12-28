import CXCompare
import RefGap
import RefCDF
import RefVariance

/-! Centered information for all admissible s. The only mathematical
inputs to Law.centered are the density axioms and the parameter range. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND
open Dimension CX Center
variable {n : ℕ} {s α : ℝ} {f : Space n → ℝ}

theorem Law.matching (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    ∃ F c, Match (sampling f) (information f) (cube n) (W n s) F n s c := by
  obtain ⟨F,hF,he⟩ := info_arc h hn
  obtain ⟨hc,hc'⟩ := Ref.tilted_exact hs
  refine ⟨F,(Ref.normC n s)^(1/(n:ℝ)),hn,Real.rpow_pos_of_pos hc _,hF,info_meas h,
    W_measurable n s,info_nn h,Ref.W_nonneg hs,he,?_⟩
  intro t ht
  rw [tilt,hc' t ht,mul_pow,rroot hc.le hn]

theorem Law.moments (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    Integrable (information f) (sampling f) ∧
    Integrable (fun x => (information f x)^2) (sampling f) ∧
    (∫ x,information f x ∂sampling f) ≤ mu n s := by
  letI := h.sampling_prob
  obtain ⟨_,_,hm⟩ := h.matching hn hs
  have h2 := hm.second (Ref.W_integrable hs) (Ref.W_second_integrable hs)
  have hi := unlift_first hm.xm h2
  exact ⟨hi,h2,(hm.mean hi (Ref.W_integrable hs)).trans_eq (Ref.W_mean hs)⟩

theorem reference_density (hs : 0 < 1+(n:ℝ)*s) {t : ℝ} (ht : 0 < t) :
    p (cube n) (W n s) t = Real.exp (-t)*(Ref.normC n s * Ref.T s t ^ n) := by
  rw [p,tilt,(Ref.tilted_exact hs).2 t ht]

theorem Law.variance (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (d : ℝ)
    (hd : 0 < d) (he : (∫ x,information f x ∂sampling f)+d = mu n s) :
    let m := ∫ x,information f x ∂sampling f
    let v := ∫ x,(information f x-m)^2 ∂sampling f
    let L := ∫ t in Ioo (0:ℝ) d, (d-t)^2 * p (cube n) (W n s) t
    let U := ∫ y,(max (d-W n s y) 0)^2 ∂cube n
    0 < L ∧ L ≤ U ∧ U ≤ Ref.sigma2 n s - v := by
  letI := h.sampling_prob
  obtain ⟨_,_,hm⟩ := h.matching hn hs
  obtain ⟨hi,h2,_⟩ := h.moments hn hs
  have hj := Ref.W_integrable hs
  have hj2 := Ref.W_second_integrable hs
  have hmean := he.trans (Ref.W_mean hs).symm
  have ho := (hm.calls hi hj hd.le hmean).1.weak
  have hg := Ref.shifted_gap hi hj h2 hj2 hm.xn hmean ho
  rw [Ref.W_mean hs,Ref.W_variance hs] at hg
  exact ⟨Ref.lowTest_pos hm.ym hd hm.positive,
    Ref.lowTest_le hm.ym (Ref.side_integrals hj hj2 d).2.1,hg⟩

theorem Law.centered (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    let P := sampling f
    let Y := information f
    let m := ∫ x,Y x ∂P
    let v := ∫ x,(Y x-m)^2 ∂P
    let d := mu n s-m
    let X := fun x => Y x-m
    let X₀ := fun y => W n s y - mu n s
    let A := fun z => Z Y z - (m+1)
    let C := fun z => Z (W n s) z - (mu n s+1)
    let L := ∫ t in Ioo (0:ℝ) d, (d-t)^2 * p (cube n) (W n s) t
    let U := ∫ y,(max (d-W n s y) 0)^2 ∂cube n
    0 ≤ d ∧
    (∫ z,Z Y z ∂P.prod noise) = m+1 ∧
    (∫ z,Z (W n s) z ∂(cube n).prod noise) = mu n s+1 ∧
    ConvexOrder P X (cube n) X₀ ∧
    ConvexOrder (P.prod noise) A ((cube n).prod noise) C ∧
    (0 < d → Strict P X (cube n) X₀ ∧
      Strict (P.prod noise) A ((cube n).prod noise) C ∧
      0 < L ∧ L ≤ U ∧ U ≤ Ref.sigma2 n s-v) := by
  letI := h.sampling_prob
  obtain ⟨_,_,hm⟩ := h.matching hn hs
  obtain ⟨hi,_,hme⟩ := h.moments hn hs
  have he := hm.center hi (Ref.W_integrable hs)
  rw [Ref.W_mean hs] at he
  obtain ⟨ha,hb⟩ := he
  refine ⟨sub_nonneg.mpr hme,Z_mean hi,?_,ha.weak,hb.weak,
    fun hd => ⟨ha.strict hd,hb.strict hd,h.variance hn hs _ hd (by ring)⟩⟩
  rw [Z_mean (Ref.W_integrable hs),Ref.W_mean hs]

end Planar.ND
