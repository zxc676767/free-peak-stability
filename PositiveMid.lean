import PositiveMoment

/-! Exact log-midpoint inequalities by matching the two outer moments. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Pos
variable {D : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {n : ℕ} {A T q h : ℝ}

theorem gap_int (hn : n = 1 ∨ n = 2) (ht : 0 < T) (A : ℝ)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = D t ^ n)
    (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1) (hq : 1 < q) :
    Integrable (Wt q (gap D n A T)) ∧
    (∫ t, Wt q (gap D n A T) t) =
      (normalized n ν q - A^n*T^(q-1))/((q-1)*factor n q) := by
  obtain ⟨hi,hi'⟩ := data_int he hv hq
  obtain ⟨hj,hj'⟩ := cone_int hn ht A hq
  unfold Wt at hi hj hi' hj' ⊢
  simp only [gap,mul_sub]
  exact ⟨hi.sub hj,by rw [integral_sub hi hj,hi',hj',sub_div]⟩

theorem compare (hn : n = 1 ∨ n = 2) (ha : 0 < A) (ht : 0 < T)
    (hd : Radius D) (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = D t ^ n)
    (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1) (hq : 1 < q) (hh : 0 < h)
    (e₀ : normalized n ν q = A^n*T^(q-1))
    (e₂ : normalized n ν (q+h+h) = A^n*T^(q+h+h-1)) :
    A^n*T^(q+h-1) ≤ normalized n ν (q+h) := by
  obtain ⟨u,v,hu,hsg⟩ := test_sign hd ha ht n hh
  obtain ⟨i₀,h₀⟩ := gap_int hn ht A he hv hq
  obtain ⟨i₁,h₁⟩ := gap_int hn ht A he hv (show 1 < q+h by linarith)
  obtain ⟨i₂,h₂⟩ := gap_int hn ht A he hv (show 1 < q+h+h by linarith)
  let F := fun x => Wt x (gap D n A T)
  have hle : (∫ t, F (q+h+h) t + (u*v)*F q t) ≤ ∫ t, (u+v)*F (q+h) t := by
    apply integral_mono (i₂.add (i₀.const_mul _)) (i₁.const_mul _)
    intro t
    simp only [Pi.add_apply,F,Wt,wt]
    by_cases hp : 0 < t
    · have hst (x : ℝ) : t^(x+h-2) = t^(x-2)*t^h := by
        rw [← Real.rpow_add hp]; congr 1;ring
      rw [hst (q+h),hst q]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hp.le (q-2)) (hsg t)]
    · simp [gap,cut,indicator,hp]
  unfold F at hle
  rw [integral_add i₂ (i₀.const_mul _),integral_const_mul,integral_const_mul,
    h₀,h₁,h₂,e₀,e₂,sub_self,sub_self,zero_div,zero_div,mul_zero,add_zero] at hle
  have hp := mul_pos (show 0 < q+h-1 by linarith) (factor_pos n (show 0 < q+h by linarith))
  have h := nonneg_of_mul_nonneg_right hle hu
  rw [le_div_iff₀ hp,zero_mul] at h
  exact sub_nonneg.mp h

theorem mid_strict (hn : n = 1 ∨ n = 2) (hd : Radius D)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ν.real (Ici t) = D t ^ n)
    (hv : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) 1)
    (hp : ∀ v : ℝ, 0 < v → 0 < normalized n ν v)
    {x y : ℝ} (hx : 1 < x) (hy : x < y) :
    Real.log (normalized n ν x) + Real.log (normalized n ν y) ≤
      2 * Real.log (normalized n ν ((x+y)/2)) := by
  let F := normalized n ν
  let l := (Real.log (F y) - Real.log (F x))/(y-x)
  let T := Real.exp l
  let A := Real.exp ((Real.log (F x)-(x-1)*l)/(n:ℝ))
  have ha : 0 < A := Real.exp_pos _
  have ht : 0 < T := Real.exp_pos _
  have hN : (n:ℝ) ≠ 0 := by rcases hn with rfl|rfl <;> norm_num
  have hl (v : ℝ) : Real.log (A^n*T^(v-1)) = Real.log (F x)+(v-x)*l := by
    rw [Real.log_mul (pow_pos ha _).ne' (Real.rpow_pos_of_pos ht _).ne',
      Real.log_pow,Real.log_rpow ht]
    unfold A T
    rw [Real.log_exp,Real.log_exp]
    field_simp
    ring
  have matchAt (v : ℝ) (hv : 0 < v)
      (e : Real.log (F v) = Real.log (F x)+(v-x)*l) : F v = A^n*T^(v-1) :=
    Real.log_injOn_pos (hp v hv) (mul_pos (pow_pos ha _) (Real.rpow_pos_of_pos ht _))
      (e.trans (hl v).symm)
  have el : (y-x)*l = Real.log (F y)-Real.log (F x) :=
    mul_div_cancel₀ _ (sub_pos.mpr hy).ne'
  let h := (y-x)/2
  have ee : x+h+h=y := by unfold h;ring
  have h0 := matchAt x (by linarith) (by ring)
  have h2 := matchAt y (by linarith) (by rw [el];ring)
  have hle := compare hn ha ht hd he hv hx (show 0 < h by unfold h;linarith) h0
    (by rw [ee]; exact h2)
  rw [show x+h=(x+y)/2 by unfold h;ring] at hle
  have hm := Real.log_le_log (mul_pos (pow_pos ha _) (Real.rpow_pos_of_pos ht _)) hle
  rw [hl] at hm
  change Real.log (F x) + Real.log (F y) ≤ _
  linarith only [hm,el]

end Planar.Pos
