import IGHModel
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IGH
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L E : ℝ}
  {F : Dir (m+2) → ℝ} {δ d l : ℕ → ℝ}
  {G : ℕ → Space (m+2) → ℝ} {R : ℕ → Trial m}


def Clear (s : ℝ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (p : Space (m+2)) :=
  ∃ b x, YJ.fitScore s K F b x = YJ.joint s K F ∧
    ∀ᵐ ω ∂(σ (m+2)).restrict (ICW.contact K p), 0≤YJ.residual K F b x ω

def Report (s : ℝ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) :=
  (∃ p∈K.extremePoints ℝ, ∀ u∈K, model s K F u ≤ model s K F p) ∧
  (relaxed K F = 0 → ∀ p, IGM.peak s K F p=0) ∧
  (0<relaxed K F → (0<base s K F ∧ base s K F ≤ lower m s) ∧
    (∀ p, model s K F p = base s K F ↔ Clear s K F p) ∧
    (∀ p, Clear s K F p → model s K F p ≤ lower m s) ∧
    (∀ M : ℝ, (∀ c∈Ioo (-1:ℝ) 1, ICZ.priceStar (m+2) s c ≤ M) →
      ∀ p, base s K F ≤ model s K F p ∧
        model s K F p ≤ lower m s * (M/YH.price (m+2) s 0)))

theorem report (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    Report s K F := by
  obtain ⟨_,_,_,hm⟩ := motion h hs
  obtain ⟨p,hp,hg⟩ := IGM.worst hm (by omega) hs
  have hv : 0<2*volume.real K := by rw [h.unit]; norm_num
  refine ⟨⟨p,hp,fun u hu => div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (hg u hu) hv.le) (Real.sqrt_nonneg _)⟩,zero h hs,?_⟩
  intro he
  have hb : 0<base s K F ∧ base s K F ≤ lower m s :=
    YG.global_lower h hs ((PC.energy_iff h).mp he)
  have hh (u) : model s K F u = base s K F ↔ Clear s K F u := by
    unfold model base
    rw [div_left_inj' (Real.sqrt_pos.mpr he).ne',div_left_inj' hv.ne',eq_comm]
    exact (IGM.premium hm (by omega) hs u).2
  refine ⟨hb,hh,fun u hu => ((hh u).mpr hu).trans_le hb.2,?_⟩
  intro M hM u
  obtain ⟨_,ht,hl⟩ := compare h hs hM u
  have hi := YH.price_pos (by omega) hs YJ.zero_mem
  have hM' := hi.trans_le ((IDE.premium (by omega) hs YJ.zero_mem).le.trans (hM _ YJ.zero_mem))
  exact ⟨ht,hl.trans (mul_le_mul_of_nonneg_right hb.2 (div_pos hM' hi).le)⟩

end Planar.IGH