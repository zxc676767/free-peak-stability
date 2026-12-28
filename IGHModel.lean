import IGMBound
import IGMResult
import IGMVanish
import YGFinal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IGH
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L E : ℝ}
  {F : Dir (m+2) → ℝ} {δ d l : ℕ → ℝ}
  {G : ℕ → Space (m+2) → ℝ} {R : ℕ → Trial m}


theorem motion (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∃ S' T' d', QC.Motion K S' T' d' F := by
  obtain ⟨R,_,hr,_⟩ := OU.realize h OQ.shrink_in OQ.shrink_lim hs
  exact ⟨_,_,_,ZT.recovery_motion h.body h.center h.square hr
    (fun j => (OQ.shrink_in j).1) OQ.shrink_lim⟩

theorem zero (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (he : relaxed K F=0) (p : Space (m+2)) : IGM.peak s K F p=0 := by
  obtain ⟨_,_,_,hm⟩ := motion h hs
  obtain ⟨M,_,hM⟩ := IDE.star_cap (by omega) hs
  obtain ⟨b,x,hx⟩ := (PC.energy_zero_iff h).mp he
  have hc : QC.cost K F b x=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with ω hω
    simp [hω]
  obtain ⟨hp,hl,_⟩ := IGM.envelope hm (by omega) hs p hM
  have hg := IGM.cap hm (by omega) hs p hM b x
  rw [hc,zero_mul] at hg
  exact le_antisymm hg (hp.trans hl)

def lower (m : ℕ) (s : ℝ) :=
  liminf (fun ε => FP.modulus (m+2) s ε/Real.sqrt ε) (𝓝[>] (0:ℝ))

def base (s : ℝ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) :=
  (YJ.joint s K F/(2*volume.real K))/Real.sqrt (relaxed K F)

def model (s : ℝ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (p : Space (m+2)) :=
  (IGM.peak s K F p/(2*volume.real K))/Real.sqrt (relaxed K F)

theorem compare (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    {M : ℝ} (hM : ∀ c∈Ioo (-1:ℝ) 1, ICZ.priceStar (m+2) s c ≤ M) (p : Space (m+2)) :
    0≤base s K F ∧ base s K F ≤ model s K F p ∧
    model s K F p ≤ base s K F * (M/YH.price (m+2) s 0) := by
  obtain ⟨_,_,_,hm⟩ := motion h hs
  obtain ⟨h₀,h₁,h₂⟩ := IGM.envelope hm (by omega) hs p hM
  unfold base model
  have hv : 0≤2*volume.real K := by rw [h.unit]; norm_num
  have ht := Real.sqrt_nonneg (relaxed K F)
  refine ⟨div_nonneg (div_nonneg h₀ hv) ht,
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h₁ hv) ht,?_⟩
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h₂ hv) ht).trans_eq ?_
  ring

end Planar.IGH