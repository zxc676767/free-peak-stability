import Z8BScore
noncomputable section
open Set
namespace Planar.Z8E
set_option maxHeartbeats 800000

variable {K l h d a b x y z c p q w t r m : ℝ} {n : ℕ}


/-- The stronger estimate in the small-deficit case avoids paying a
second-derivative cost there. -/
def allowance (d : ℝ) := if d ≤ 1/5 then (0.53:ℝ) else 0.53+0.2*d

theorem endpoint (hl : l ≤ x) (hh : x ≤ h)
    (h₁ : l^2+a ≤ b*l) (h₂ : h^2+a ≤ b*h) :
    x^2+a ≤ b*x := by
  rcases le_total (x+l) b with e|e
  · linarith only [h₁,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr e)]
  · have g : b ≤ h+x := by linarith
    linarith only [h₂,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr g)]

theorem split_product (hc : c ≤ K/2)
    (hp : p+q=1) (hm : K * min p q ≤ c) : p*q*K^2 ≤ c*(K-c) := by
  rcases le_total p q with e|e
  · rw [min_eq_left e] at hm
    rw [show q=1-p by linarith]
    linarith only [mul_nonneg (sub_nonneg.mpr hm)
      (show 0 ≤ K-c-K*p by linarith)]
  rw [min_eq_right e] at hm
  rw [show p=1-q by linarith]
  linarith only [mul_nonneg (sub_nonneg.mpr hm)
    (show 0 ≤ K-c-K*q by linarith)]

theorem mass_point (hK : 0 < K) (hc : 0 < c) (hc' : c ≤ 0.4)
    (hp : p+q=1) (hm : K * min p q ≤ c) (hd : 0 ≤ d)
    (hs : (z-c)*c ≤ p*q*d) (h₀ : d ≤ b*K)
    (h₁ : K^2+d ≤ 2*b*K) (h₂ : 0.4^2+d/4 ≤ b*0.4) :
    z ≤ b := by
  rcases le_total c (K/2) with e|e
  · have hh : (z-c)*K^2 ≤ (K-c)*d := by
      apply le_of_mul_le_mul_left _ hc
      linarith only [mul_le_mul_of_nonneg_right (split_product e hp hm) hd,
        mul_le_mul_of_nonneg_right hs (sq_nonneg K)]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hK)
    rcases le_total (K^2) d with h|h
    · linarith only [hh,mul_le_mul_of_nonneg_left h hc.le,mul_le_mul_of_nonneg_right h₀ hK.le]
    linarith only [hh,mul_le_mul_of_nonneg_right e (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_right h₁ hK.le]
  apply le_of_mul_le_mul_right _ hc
  have he : p*q ≤ 1/4 := by
    rw [show q=1-p by linarith]
    linarith only [sq_nonneg (2*p-1)]
  have H := endpoint (a:=d/4) (b:=b) e hc' (by linarith only [h₁]) h₂
  linarith only [H,hs,mul_le_mul_of_nonneg_right he hd]

def floorK (n : ℕ) : ℝ := if n=2 then 0.504 else 0.521

theorem arithmetic (_hd : 0 ≤ d) (hu : d ≤ 11/36)
    (hd₂ : n=2 → d ≤ 0.293) (hK : floorK n ≤ K) (huK : K ≤ 0.8) :
    d ≤ allowance d*K ∧ K^2+d ≤ 2*allowance d*K ∧
    0.4^2+d/4 ≤ allowance d*0.4 := by
  have hb : 0 ≤ allowance d := by
    unfold allowance
    split <;> linarith
  have he : d ≤ allowance d*floorK n ∧
      (floorK n)^2 + d ≤ (2*allowance d)*floorK n := by
    unfold floorK allowance
    by_cases h : n = 2
    · rw [if_pos h]
      have hh := hd₂ h
      split <;> constructor <;> linarith
    rw [if_neg h]
    split <;> constructor <;> linarith
  have h₂ : 0.4^2+d/4 ≤ allowance d*0.4 := by
    unfold allowance
    split <;> linarith
  exact ⟨he.1.trans (mul_le_mul_of_nonneg_left hK hb),
    endpoint hK huK he.2 (by linarith only [h₂]),h₂⟩

/-- Inputs coming solely from the three integrated quantiles, prior to
any numerical cutoff in the Stein argument. Here M is the positive
mass of the signed measure, C is the integrated information quantile,
and Z includes the singular part at the right endpoint. -/
structure Splits (n : ℕ) (d M : ℝ) (C G Z : ℝ → ℝ) : Prop where
  mass : M = ⨆ p : Ioo (0:ℝ) 1, Z p
  gamma : ∀ p ∈ Ioo (0:ℝ) 1, G p ≤ 0.4
  median : (if n=2 then (0.37:ℝ) else 0.38) ≤ G (1/2)
  upper : ∀ p ∈ Ioo (0:ℝ) 1, C p ≤ G p
  positive : ∀ p ∈ Ioo (0:ℝ) 1, 0 < C p
  concave : ∀ p ∈ Ioo (0:ℝ) 1, 2*C (1/2)*min p (1-p) ≤ C p
  first : ∀ p ∈ Ioo (0:ℝ) 1, G p^2-p*(1-p)*d ≤ C p^2
  second : ∀ p ∈ Ioo (0:ℝ) 1, (Z p-C p)*C p ≤ p*(1-p)*d

theorem dimension (hn : 2 ≤ n) (hw : w = 1/Real.sqrt n) (hd : w < 1-d) :
    0 < w ∧ w ≤ 0.708 ∧ (n=2 → d ≤ 0.293) := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [hw]
  have hp : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_,?_⟩
  · have hh : (1.413:ℝ) ≤ Real.sqrt (n:ℝ) :=
      (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    linarith
  intro e
  rw [hw,e,Nat.cast_ofNat] at hd
  have h₂ : Real.sqrt 2 ≤ 1.4143 := by
    rw [Real.sqrt_le_iff]
    norm_num
  rw [div_lt_iff₀ (by positivity : 0 < Real.sqrt 2)] at hd
  by_contra! ha
  linarith only [hd,h₂,mul_lt_mul_of_pos_right
    (show 1-d < 0.707 by linarith) (by positivity : 0 < Real.sqrt 2)]

theorem Splits.bound {M : ℝ} {C G Z : ℝ → ℝ} (s : Splits n d M C G Z)
    (hd : 0 ≤ d) (hu : d ≤ 11/36) (hd₂ : n=2 → d ≤ 0.293) :
    M ≤ allowance d := by
  have hp : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hK : 0 < 2*C (1/2) := by have := s.positive _ hp; positivity
  have hh : 2*C (1/2) ≤ 0.8 := by linarith only [(s.upper _ hp).trans (s.gamma _ hp)]
  have h₀ : floorK n ≤ 2*C (1/2) := by
    have h := s.first _ hp
    have hs := s.median
    unfold floorK
    by_cases e : n=2
    · rw [if_pos e] at hs ⊢
      apply le_of_sq_le_sq _ hK.le
      nlinarith only [h,hd₂ e,hs]
    rw [if_neg e] at hs ⊢
    apply le_of_sq_le_sq _ hK.le
    nlinarith only [h,hu,hs]
  obtain ⟨t₀,t₁,t₂⟩ := arithmetic hd hu hd₂ h₀ hh
  letI : Nonempty (Ioo (0:ℝ) 1) := ⟨⟨1/2,hp⟩⟩
  rw [s.mass]
  refine ciSup_le (fun p => ?_)
  exact mass_point hK (s.positive _ p.property)
    ((s.upper _ p.property).trans (s.gamma _ p.property)) (by ring)
    (s.concave _ p.property) hd (s.second _ p.property) t₀ t₁ t₂

end Planar.Z8E