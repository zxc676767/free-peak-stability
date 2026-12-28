import YBIntercept

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YB
open YH YJ
variable {n : ℕ} {s c d z t β : ℝ}

/-- The value and the complete intercept equality set, with the binary
masses normalized to sum to one. -/
structure Opt (n : ℕ) (s t c β : ℝ) : Prop where
  range : β∈Ico (-1:ℝ) 0
  least : IsLeast (value n s t '' Icc (-1:ℝ) t) (price n s c)
  eq : ∀ u∈Icc (-1:ℝ) t, value n s t u=price n s c ↔ u=β
  gap : price n s 0 < price n s c

theorem gain_formula (ht : 1<t) (n : ℕ) (s c β : ℝ) :
    YJ.gain n s c (P t β) (Q t β) = price n s c - (1+β)/(t+1)*cross n s t c := by
  have hp : 0<t+1 := by linarith only [ht]
  unfold YJ.gain P Q cross
  field_simp
  ring

theorem balance_of_optimal (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (ht : 1<t)
    (hc : c∈Ioo (-1:ℝ) 1) (hβ : β∈Icc (-1) t)
    (h : value n s t β=YJ.gain n s c (P t β) (Q t β)) :
    Balance n s c (P t β) (Q t β) := by
  have hp := P_nn ht hβ
  have hq := Q_nn ht hβ
  obtain ⟨d,hd,he⟩ := balance_exists hn hs hp hq
  rw [value,score_eq hn hs hp hq hd he] at h
  by_cases h₀ : d=c
  · exact h₀ ▸ he
  exact ((gain_lt hn hs hp hq (sum_pos ht hβ) hd hc he h₀).ne h.symm).elim

/-- A single bias solves the scalar saddle problem when the derivative
in the intercept vanishes or points into the feasible interval at its
left endpoint. The equality condition in the dual bound fixes the
intercept even at a tie between the two branches. -/
theorem optimum (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (ht : 1<t)
    (hz : z∈Ioo (-1:ℝ) 0) (he : a n s z=q n s) (hc : c∈Ico z 0)
    (hp : cross n s t c≤0) (h₀ : c=z ∨ cross n s t c=0) :
    Opt n s t c (intercept n s t c) := by
  have hd := domain hz (Ico_subset_Icc_self hc)
  obtain ⟨hb,hb'⟩ := intercept_range hs ht hz he hc
  have hm : intercept n s t c∈Icc (-1:ℝ) t :=
    ⟨hb.1,(hb.2.trans (zero_lt_one.trans ht)).le⟩
  have h₁ (u : ℝ) (hu : u∈Icc (-1) t) : price n s c ≤ YJ.gain n s c (P t u) (Q t u) := by
    rw [gain_formula ht]
    exact (le_sub_self_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (by linarith only [hu.1]) (by linarith only [ht])) hp)
  have h₂ : value n s t (intercept n s t c) = price n s c := by
    rw [value,score_eq hn hs (P_nn ht hm) (Q_nn ht hm) hd
      ((balance_iff hs ht hz he hc _).mpr rfl),gain_formula ht]
    rcases h₀ with h|h
    · rw [hb'.mpr h]
      ring
    rw [h,mul_zero,sub_zero]
  refine ⟨hb,⟨⟨_,hm,h₂⟩,?_⟩,?_,price_falls hn hs hz he hd zero_mem hc.1 hc.2⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact (h₁ u hu).trans (le_score hn hs (P_nn ht hu) (Q_nn ht hu) hd)
  intro u hu
  constructor
  · intro h
    apply (balance_iff hs ht hz he hc u).mp
    apply balance_of_optimal hn hs ht hd hu
    exact le_antisymm (h.trans_le (h₁ u hu)) (le_score hn hs (P_nn ht hu) (Q_nn ht hu) hd)
  rintro rfl
  exact h₂

end Planar.YB
