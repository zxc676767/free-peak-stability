import YBScore
import YBResult
import YJTrace
import ZYAtoms
import ZYEven

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YB
open YH YJ
variable {n : ℕ} {s c d z t β : ℝ}

open Dimension ND NP NJ OP OQ QC
variable {K : Set (Space n)} {S H : ℕ → Set (Space n)} {δ : ℕ → ℝ}
  {F : Dir n → ℝ} {u : ℝ} {x : Space n}

theorem even_fit (h : Motion K S H δ F) (hs : 0<1+(n:ℝ)*s)
    (hK : ∀ y∈K, -y∈K) (hF : ∀ᵐ ω ∂σ n, F (-ω)=F ω) (u : ℝ) (x : Space n) :
    fitScore s K F u 0 ≤ fitScore s K F u x ∧
      (fitScore s K F u x=fitScore s K F u 0 ↔ QC.cost K F u x=QC.cost K F u 0) := by
  have hm : posMass K F u 0-negMass K F u 0=posMass K F u x-negMass K F u x := by
    rw [diff_mass h,diff_mass h]
  have hl : posMass K F u 0+negMass K F u 0≤posMass K F u x+negMass K F u x := by
    rw [sum_mass h,sum_mass h]
    exact ZY.even_cost h.body h.interior h.square hK hF u x
  rw [←sum_mass h u x,←sum_mass h u 0]
  exact score_compare h.pos hs (plus_nn _ _) (minus_nn _ _) (plus_nn _ _) (minus_nn _ _) hm hl

theorem scaled_fit (h : Motion K S H δ F) (hs : 0<1+(n:ℝ)*s)
    (hm : (∫ ω, power K ω*F ω ∂σ n)=0)
    (ht : 1<t) (h₂ : ∀ᵐ ω ∂σ n, F ω=t ∨ F ω= -1)
    (hu : u∈Icc (-1:ℝ) t) :
    fitScore s K F u 0=volume.real K*n*value n s t u := by
  have hv := ZY.two_values h.pos h.body h.interior h.square hm ht.le h₂ u
  rw [abs_of_nonneg (sub_nonneg.mpr hu.2),abs_of_nonpos (sub_nonpos.mpr hu.1)] at hv
  have hp : 0<t+1 := by linarith only [ht]
  have hP : posMass K F u 0=volume.real K*n*P t u := by
    rw [(masses h _ _).1,hm,P,←mul_div_assoc,eq_div_iff hp.ne']
    linarith only [hv]
  have hQ : negMass K F u 0=volume.real K*n*Q t u := by
    rw [(masses h _ _).2,hm,Q,←mul_div_assoc,eq_div_iff hp.ne']
    linarith only [hv]
  rw [fitScore,hP,hQ,score_scaled h.pos hs (P_nn ht hu) (Q_nn ht hu)
    (mul_nonneg h.body.pos.le (Nat.cast_nonneg _)),value]

theorem outside_fit (h : Motion K S H δ F) (hs : 0<1+(n:ℝ)*s)
    (hm : (∫ ω, power K ω*F ω ∂σ n)=0)
    (ht : 1<t) (hc : c∈Ioo (-1:ℝ) 1) (hu : u∉Icc (-1:ℝ) t) (x : Space n) :
    volume.real K*n*price n s c < fitScore s K F u x := by
  have hd := diff_mass h u x
  rw [hm] at hd
  exact score_outside h.pos hs hc (plus_nn _ _) (minus_nn _ _)
    (mul_pos h.body.pos (Nat.cast_pos.mpr h.pos)) hd
    (by rcases not_and_or.mp hu with hl|hr
        · exact .inl (lt_of_not_ge hl)
        exact .inr (ht.trans (lt_of_not_ge hr)))

end Planar.YB
