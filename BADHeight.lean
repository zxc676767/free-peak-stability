import BADHull
import BAPGeometry
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAD
open Dimension ND NP NJ OP OT OQ BL HG
variable {n : ℕ} {A B C K Y : Set (Space n)} {a r b c t l d : ℝ}
  {S H J U : ℕ → Set (Space n)} {δ : ℕ → ℝ} {F : Dir n → ℝ}
  {ω : Dir n} {p : Dual n}
open Ref JS LU
variable {s u v y : ℝ} {f g : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {o w z x : Space n} {D N : ℝ}

def weight (s u v : ℝ) := 2+2*((T s v+1)*(T s u+1)/(T s v-T s u))

theorem weight_pos (h : Roots n s u v) : 0<weight s u v := by
  have hv := T_pos s (h.lo.trans h.hi)
  have hu := T_pos s h.lo
  have hd := sub_pos.mpr (T_strict s h.hi)
  unfold weight
  positivity

theorem amp (h : Roots n s u v) (hy : 0<y) (hc : 0≤c) (hc' : c≤1) :
    (T s y+c)*(1+|2*alpha s u v c y-1|) ≤ weight s u v*(1+T s y) := by
  have hu := T_pos s h.lo
  have hv := T_pos s (h.lo.trans h.hi)
  have ht := T_pos s hy
  have hd := sub_pos.mpr (T_strict s h.hi)
  have hl := add_pos_of_pos_of_nonneg ht hc
  have h₁ : |T s v-T s y|≤(T s v+1)*(1+T s y) := by
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have h₂ := mul_le_mul h₁ (add_le_add_right hc' (T s u)) (by positivity) (by positivity)
  have h₃ := div_le_div_of_nonneg_right h₂ hd.le
  have h₄ := abs_sub (2*alpha s u v c y) 1
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_one] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₄ hl.le
  rw [mul_add,mul_left_comm _ (2:ℝ),alpha,abs_div,abs_of_pos hl,mul_div_cancel₀ _ hl.ne',
    abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg hu hc),bracket,abs_div,abs_of_pos hd] at h₅
  unfold weight alpha bracket
  simp only [div_eq_mul_inv] at h₅ h₃ ⊢
  linarith only [h₃,h₅,hc']

theorem input (hn : 0<n) (h : Roots n s u v) (hf : Law s f)
    (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f) (hc' : offsetF s u v f≤1)
    (he : MeasurePreserving e volume volume) (hy : 0<y)
    (hA : A=move (normalized f v e o) (-w) z) (hB : B=move (normalized f u e o) w z)
    (hp : Pair A B C) (ha : volume.real A=1)
    (hY : Y=BAP.slice s u v f e o w z y)
    (hN : HG.delta C A+HG.delta C B≤N*d) :
    (T s y+offsetF s u v f)^n*HG.delta Y C ≤
      (T s y+offsetF s u v f)^n*|volume.real Y-1| +
      3*weight s u v^n*N*d*(1+T s y)^n := by
  subst A B Y
  have hl := T_pos s hy
  have hi := level_bound (a:=alpha s u v (offsetF s u v f) y)
    hn hp (BAP.slice_solid hf hk hc he o w z hy) ha
  have he' : Enclosed (move (normalized f v e o) (-w) z) (move (normalized f u e o) w z)
      (BAP.slice s u v f e o w z y) (alpha s u v (offsetF s u v f) y) := by
    by_cases hm : y∈Icc u v
    · exact Or.inl (BAP.common hn h hf hk hc he o w z hm)
    exact Or.inr (BAP.exterior_support hn h hf hk hc he o w z hy (by
      by_cases h₁ : y<u
      · exact Or.inl h₁
      exact Or.inr (lt_of_not_ge fun h₂ => hm ⟨le_of_not_gt h₁,h₂⟩)))
  apply (mul_le_mul_of_nonneg_left (hi he') (by positivity : 0≤(T s y+offsetF s u v f)^n)).trans
  rw [mul_add]
  apply add_le_add le_rfl
  have hb := pow_le_pow_left₀ (by positivity) (amp h hy hc hc') n
  rw [mul_pow,mul_pow] at hb
  linarith only [mul_le_mul hb hN (add_nonneg (delta_nn _ _) (delta_nn _ _))
    (by have := weight_pos h; positivity)]

end Planar.BAD
