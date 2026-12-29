import Z7NStream
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7N
variable {n : ℕ} {a b x y z t : ℝ}

open QP JP
variable {B : Blocks} {R : ℕ → Measure ℝ} {β : ℝ} {p : Family}

def stdScale (β : ℝ) (j : ℕ) := Real.sqrt (β*endAt 1 j)

theorem ends_strict : StrictMono (endAt 1) :=
  fun _ _ hi => offset_strict one_pos (Nat.succ_lt_succ hi)

theorem scale_sq (hb : 0 < β) (j : ℕ) : stdScale β j ^ 2 = β*endAt 1 j :=
  Real.sq_sqrt (mul_nonneg hb.le (Nat.cast_nonneg _))

theorem scale_top (hb : 0 < β) : Tendsto (stdScale β) atTop atTop :=
  QS.sqrt_top.comp (((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    ends_strict.tendsto_atTop).const_mul_atTop hb)

theorem past_limit (hb : 0 < β) : Tendsto
    (fun j => β * (offset 1 j:ℝ) / (stdScale β j)^2) atTop (𝓝 0) := by
  apply (offset_small one_pos).congr'
  filter_upwards with j
  rw [scale_sq hb,mul_div_mul_left _ _ hb.ne']
  rfl

theorem Good.endpoint (h : Good B R β) (g : Series (process B) p) (j : ℕ) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ Integrable (fun x => x^2) P ∧
      (∫ x, x^2 ∂P) = β * offset 1 j ∧
      laws (process B) p (endAt 1 j) = divide (plus P (R j)) ((stdScale β j)^2) := by
  obtain ⟨P,a,hP⟩ := h.past j
  obtain ⟨b,hb⟩ := h.complete j
  have he : Cert (initial B (endAt 1 j))
      (plus P (R j)) (β*endAt 1 j) (a+b) := by
    rw [endAt,offset_succ,one_mul]
    exact h.append le_rfl hP hb
  obtain ⟨_,_,hl⟩ := he.same (g.density _)
  exact ⟨P,hP.rprob,hP.mom.two,hP.mom.variance,by rw [scale_sq h.pos];exact hl⟩

theorem Good.decompose (h : Good B R β) (g : Series (process B) p) :
    ∃ P : ℕ → Measure ℝ, (∀ j, IsProbabilityMeasure (P j)) ∧
      (∀ j, Integrable (fun x => x^2) (P j)) ∧
      Tendsto (fun j => (∫ x, x^2 ∂P j)/(stdScale β j)^2) atTop (𝓝 0) ∧
      ∀ j, laws (process B) p (endAt 1 j) = divide (plus (P j) (R j)) ((stdScale β j)^2) := by
  choose P hp hi he hl using h.endpoint g
  exact ⟨P,hp,hi,by simp_rw [he];exact past_limit h.pos,hl⟩

def msize (j : ℕ) := width j - 1
theorem msize_pos (j : ℕ) : 0 < msize j := by
  have h := width_ge j
  unfold msize; omega
theorem msize_succ (j : ℕ) : msize j + 1 = width j :=
  Nat.sub_add_cancel (width_pos j)
theorem msize_top : Tendsto msize atTop atTop :=
  (show StrictMono msize by
    intro j k hj
    have e := width_strict hj
    rw [← msize_succ,← msize_succ] at e
    exact Nat.lt_of_succ_lt_succ e).tendsto_atTop

theorem size_ratio : Tendsto (fun j => (msize j:ℝ)/endAt 1 j) atTop (𝓝 1) := by
  have he := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp ends_strict.tendsto_atTop).const_div_atTop 1
  have ht := (offset_main one_pos).sub he
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with j
  simp only [Function.comp_apply,endAt,Pi.sub_apply,Nat.cast_one,one_mul,← sub_div]
  rw [← msize_succ j, Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

theorem size_scale (hb : 0 < β) : Tendsto
    (fun j => Real.sqrt (msize j:ℝ) / stdScale β j) atTop (𝓝 (1/Real.sqrt β)) := by
  have ht := size_ratio.sqrt.div_const (Real.sqrt β)
  rw [Real.sqrt_one] at ht
  apply ht.congr'
  filter_upwards with j
  rw [stdScale,Real.sqrt_mul hb.le,Real.sqrt_div (Nat.cast_nonneg _),div_div,
    mul_comm (Real.sqrt β)]

end Planar.Z7N
