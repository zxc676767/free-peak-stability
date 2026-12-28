import YHQuantile
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YJ
open Ref YH
variable {n : ℕ} {s c d P Q r h : ℝ}


def Balance (n : ℕ) (s c P Q : ℝ) : Prop :=
  P * (a n s c - q n s) = Q * (a n s (-c) - q n s)

theorem flip (hc : c ∈ Ioo (-1:ℝ) 1) : -c ∈ Ioo (-1:ℝ) 1 :=
  ⟨by linarith only [hc.2],by linarith only [hc.1]⟩

theorem balance_exists (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q) :
    ∃ c ∈ Ioo (-1:ℝ) 1, Balance n s c P Q := by
  obtain ⟨z,hz,he⟩ := a_mean hn hs
  have hz' : z≤-z := by linarith only [hz.2]
  have hb : Icc z (-z) ⊆ Ioo (-1:ℝ) 1 := fun y hy =>
    ⟨hz.1.trans_le hy.1,hy.2.trans_lt (by linarith only [hz.1])⟩
  have hc := (a_cont hs).mono hb
  have hu : ContinuousOn (fun c => a n s (-c)) (Icc z (-z)) :=
    (a_cont hs).comp continuous_neg.continuousOn (fun _ ht => flip (hb ht))
  have hv := (a_strict hs).antitoneOn (hb (left_mem_Icc.mpr hz')) (hb (right_mem_Icc.mpr hz')) hz'
  rw [he] at hv
  obtain ⟨c,ht,hy⟩ := intermediate_value_Icc' hz'
    ((continuousOn_const (c:=P) |>.mul (hc.sub (continuousOn_const (c:=q n s)))).sub
    (continuousOn_const (c:=Q) |>.mul (hu.sub (continuousOn_const (c:=q n s)))))
    (show (0:ℝ) ∈ _ from ⟨by
      rw [neg_neg,he,sub_self,mul_zero,sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hP (sub_nonpos.mpr hv), by
      rw [he,sub_self,mul_zero]; exact sub_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos hQ (sub_nonpos.mpr hv))⟩)
  exact ⟨c,hb ht,sub_eq_zero.mp hy⟩

theorem balance_unique (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q) (hp : 0<P+Q)
    (hc : c ∈ Ioo (-1:ℝ) 1) (hd : d ∈ Ioo (-1:ℝ) 1)
    (h₁ : Balance n s c P Q) (h₂ : Balance n s d P Q) : c=d := by
  suffices ∀ u v, u ∈ Ioo (-1:ℝ) 1 → v ∈ Ioo (-1:ℝ) 1 → Balance n s u P Q →
      Balance n s v P Q → ¬u<v from
    le_antisymm (le_of_not_gt (this d c hd hc h₂ h₁)) (le_of_not_gt (this c d hc hd h₁ h₂))
  intro u v hu hv h₃ h₄ huv
  have ht := a_strict hs hu hv huv
  have hu' := a_strict hs (flip hv) (flip hu) (neg_lt_neg huv)
  unfold Balance at h₃ h₄
  rcases hP.eq_or_lt with h|h
  · subst P
    linarith only [h₃,h₄,mul_lt_mul_of_pos_left hu' (by linarith only [hp] : 0<Q)]
  · linarith only [h₃,h₄,mul_lt_mul_of_pos_left ht h,mul_le_mul_of_nonneg_left hu'.le hQ]

theorem balance_zero (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    Balance n s 0 P Q ↔ P=Q := by
  rw [Balance,neg_zero]
  exact ⟨fun he => mul_right_cancel₀ (sub_ne_zero.mpr (a_zero_lt hn hs).ne) he,
    fun he => by rw [he]⟩

end Planar.YJ
