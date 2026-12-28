import BBYBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BBY
open Ref XT YH ICZ
variable {n : ℕ} {s r t c x y ξ : ℝ}


def slope (n : ℕ) (t : ℝ) := t*((n:ℝ)-1)/n

def line (n : ℕ) (t x ξ : ℝ) :=
  ((n:ℝ)-1)*ξ^(n-2)*(x-t*ξ)

def cone (n : ℕ) (t x : ℝ) :=
  let a := min 1 (x/t)
  slope n t - x + 2*(x*a^(n-1)-slope n t*a^n)

theorem line_int (n : ℕ) (t x A : ℝ) :
    IntegrableOn (line n t x) (Ioc (0:ℝ) A) :=
  (show Continuous (line n t x) by unfold line;fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem line_formula (hn : 1<n) (t x : ℝ) {A : ℝ} (hA : 0≤A) :
    (∫ ξ in Ioc (0:ℝ) A, line n t x ξ)= x*A^(n-1)-slope n t*A^n := by
  have hr : (1:ℝ)<n := by exact_mod_cast hn
  have hm := sub_pos.mpr hr
  have hz (k : ℕ) : IntegrableOn (fun ξ : ℝ => ξ^k) (Ioc 0 A) :=
    (show Continuous (fun ξ : ℝ => ξ^k) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb (k : ℕ) : (∫ ξ in Ioc (0:ℝ) A, ξ^k) = A^(k+1)/((k:ℝ)+1) := by
    rw [←intervalIntegral.integral_of_le hA,integral_pow,zero_pow (by omega),sub_zero]
  have he : line n t x =
      fun ξ => ((n:ℝ)-1)*x*ξ^(n-2)-((n:ℝ)-1)*t*ξ^(n-1) := by
    funext ξ
    rw [line,show n-1=n-2+1 by omega,pow_succ]
    ring
  rw [he,integral_sub ((hz _).const_mul _) ((hz _).const_mul _),
      integral_const_mul,integral_const_mul,hb,hb,show n-2+1=n-1 by omega,
      show n-1+1=n by omega,Nat.cast_sub (by omega : 2≤n),Nat.cast_sub (by omega : 1≤n),
      Nat.cast_two,Nat.cast_one,sub_add_cancel,show (n:ℝ)-2+1=(n:ℝ)-1 by ring,slope]
  field_simp
  ring

theorem ray (hn : 1<n) (ht : 0<t) (hx : 0<x) :
    (∫ ξ in Ioc (0:ℝ) 1, |line n t x ξ|) = cone n t x := by
  let A := min 1 (x/t)
  have hA : 0≤A := le_min zero_le_one (div_pos hx ht).le
  have hh : Ioc (0:ℝ) A ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_right (min_le_left _ _)
  have he : (∫ ξ in Ioc (0:ℝ) 1, |line n t x ξ|) =
      ∫ ξ in Ioc (0:ℝ) 1, 2*(Ioc (0:ℝ) A).indicator (line n t x) ξ-line n t x ξ := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro ξ hξ
    dsimp only
    have hp := sub_pos.mpr (show (1:ℝ)<n by exact_mod_cast hn)
    have hz := hξ.1
    by_cases hb : ξ≤x/t
    · have h₁ : ξ∈Ioc (0:ℝ) A := ⟨hξ.1,le_min hξ.2 hb⟩
      have h₂ : 0≤x-t*ξ := by linarith only [(le_div_iff₀ ht).mp hb]
      have h₃ : 0≤line n t x ξ := by unfold line;positivity
      rw [Set.indicator_of_mem h₁,abs_of_nonneg h₃]
      ring
    have h₁ : ξ∉Ioc (0:ℝ) A := fun h => hb (h.2.trans (min_le_right _ _))
    have h₂ : x-t*ξ≤0 := by linarith only [(div_lt_iff₀ ht).mp (not_le.mp hb)]
    have h₃ : line n t x ξ≤0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h₂
    rw [Set.indicator_of_not_mem h₁,abs_of_nonpos h₃]
    ring
  have hi := line_int n t x 1
  rw [he,integral_sub ((hi.indicator measurableSet_Ioc).const_mul _) hi,integral_const_mul,
    setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right hh,
    line_formula hn t x hA,line_formula hn t x zero_le_one,one_pow,one_pow,cone]
  unfold A
  ring

end Planar.BBY
