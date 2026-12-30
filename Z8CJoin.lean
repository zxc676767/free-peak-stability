import Z8CStrong
import Z8GTrees
import Z8FEnd
import Z8EJoin
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8C
open ND Dimension JA
set_option maxHeartbeats 1200000
variable {n : ℕ} {f : Space n → ℝ} {a t C : ℝ}
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1
variable {X B : ℝ → ℝ} {u v p m b : ℝ}


def SteinData : Prop := ∀ n : ℕ, 2 ≤ n → ∀ f : Space n → ℝ, Law 0 f →
    ∀ b w : ℝ, b = BL.variance f/n → w = 1/Real.sqrt n →
    25/36 ≤ b → b ≤ 1 → w < b →
    ∃ (m : ℝ) (C G Z : ℝ → ℝ), 0 ≤ m ∧ Z8E.Splits n (1-b) m C G Z ∧
      (∀ t, Z8E.Forward b w m (t*Real.sqrt b) (QC.cdf f t-QC.Phi t)) ∧
      (∀ t, Z8E.Reverse b w m (-t*Real.sqrt b) (QC.Phi t-QC.cdf f t))

theorem gap_of_data (check : Z8F.Check) (s : SteinData) : AboveGap := by
  intro n hn f hf hv
  have hn' : 0 < (n:ℝ) := by positivity
  have hs : 1/Real.sqrt n < BL.variance f/n := by
    rw [div_lt_div_iff₀ (by positivity) hn', one_mul]
    exact lt_of_eq_of_lt (by rw [← sq,Real.sq_sqrt hn'.le])
      (mul_lt_mul_of_pos_right hv (Real.sqrt_pos.mpr hn'))
  rcases le_or_gt (BL.variance f/n) (25/36) with hu|hu
  · exact Z8F.middle check hn hf hs hu
  have hl : BL.variance f ≤ (n:ℝ) := (QS.raw hn hf (by norm_num : (0:ℝ) < 1) 0).1
  have hi := (div_le_one hn').mpr hl
  have hn₂ : 2 ≤ n := by
    by_contra! h
    have e : n = 1 := by omega
    subst n
    norm_num at hs hi
    exact not_le_of_gt hs hi
  obtain ⟨m,C,G,Z,hm,sp,up,lo⟩ := s n hn₂ f hf _ _ rfl rfl hu.le hi hs
  exact Z8E.large_integral hf hn₂ rfl rfl hu.le hi hs hm sp up lo

theorem gap_of_trees (P : Z8G.CoverPos 0 1 0 (5/6))
    (N : Z8G.CoverNeg 0 (16/25) 0 (5/6) 0 3) (s : SteinData) : AboveGap :=
  gap_of_data (Z8G.check_of_trees P N) s

def ratios (n : ℕ) : Set ℝ :=
  {x | ∃ f : Space n → ℝ, Law 0 f ∧ 0 < BL.variance f ∧ x = ratio f}

theorem AboveGap.dimensional (h : AboveGap)
    (ha : 0 < a) (hm : IsMaxOn Z8B.score (Ioi 0) a) :
    Tendsto (fun n => sSup (ratios n)) atTop (𝓝 (Z8B.score a)) := by
  obtain ⟨p,H,_,hp,hr⟩ := sharp_sequence ha hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hr tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0,hp] with n hn hv
    have hb : BddAbove (ratios n) := by
      refine ⟨Z8B.score a,?_⟩
      rintro x ⟨f,hf,hv',rfl⟩
      exact ((h.global ha hm).2 n hn f hf hv').le
    exact le_csSup hb ⟨p n,H.law n hn,hv,rfl⟩
  filter_upwards [eventually_gt_atTop 0,hp] with n hn hv
  apply csSup_le (show (ratios n).Nonempty from ⟨_,p n,H.law n hn,hv,rfl⟩)
  rintro x ⟨f,hf,hv',rfl⟩
  exact ((h.global ha hm).2 n hn f hf hv').le

end Planar.Z8C
