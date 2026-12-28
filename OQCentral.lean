import OQJet

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

open Polynomial
variable {P : Polynomial ℝ} {X : ℕ → Polynomial ℝ} {w : ℕ → ℝ}

theorem first (h0 : P.eval 0=0) (hw : ∀ j, 0<w j) (h : Tendsto w atTop (𝓝 0))
    (hu : Tendsto (fun j => P.eval (w j)/w j) atTop (𝓝 u)) :
    P.derivative.eval 0=u := by
  have ht : Tendsto w atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun j => (hw j).ne'⟩
  have he := (P.hasDerivAt 0).tendsto_slope_zero.comp ht
  simp only [Function.comp_def,h0,smul_eq_mul,zero_add,sub_zero,inv_mul_eq_div] at he
  exact tendsto_nhds_unique he hu

theorem second (h0 : P.eval 0=0) (hw : ∀ j, 0<w j) (h : Tendsto w atTop (𝓝 0))
    (hu : Tendsto (fun j => P.eval (w j)/w j^2) atTop (𝓝 u)) :
    P.derivative.eval 0=0 ∧ P.derivative.derivative.eval 0=2*u := by
  have h₁ : P.derivative.eval 0=0 := by
    refine first h0 hw h ?_
    have hl := hu.mul h
    rw [mul_zero] at hl
    exact hl.congr (fun j => by have := hw j;field_simp;ring)
  let Q := P /ₘ (Polynomial.X-Polynomial.C 0)
  have hp : Polynomial.X*Q=P := by simpa only [Q,ON.step,h0,map_zero,zero_add,sub_zero] using restore P 0
  have hq : Q.eval 0=0 := by
    rw [←hp] at h₁
    simpa only [derivative_mul,derivative_X,eval_add,eval_mul,eval_one,eval_X,one_mul,zero_mul,add_zero]
      using h₁
  have hl : Q.derivative.eval 0=u := by
    refine first hq hw h (hu.congr fun j => ?_)
    rw [←hp,eval_mul,eval_X]
    have := hw j
    field_simp
    ring
  refine ⟨h₁,?_⟩
  rw [←hp]
  simp only [derivative_mul,derivative_add,derivative_X,derivative_one,eval_add,eval_mul,
    eval_zero,eval_one,eval_X,hl]
  ring

theorem central (hx : Jet X P) (t : ℝ) (hw : ∀ j, 0<w j) (h : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun j => ((X j).eval (t+w j)-(X j).eval (t-w j))/(2*w j))
      atTop (𝓝 (P.derivative.eval t)) ∧
    Tendsto (fun j => ((X j).eval (t+w j)+(X j).eval (t-w j)-2*(X j).eval t)/(w j)^2)
      atTop (𝓝 (P.derivative.derivative.eval t)) := by
  have h₁ (j) : t∈Ioo (t-w j) (t+w j) := ⟨sub_lt_self _ (hw j),lt_add_of_pos_right _ (hw j)⟩
  have h₂ {f : ℕ → ℝ} (hf : ∀ j, f j∈Ioo (t-w j) (t+w j)) : Tendsto f atTop (𝓝 t) := by
    have hl := h.const_sub t
    have hr := h.const_add t
    rw [sub_zero] at hl
    rw [add_zero] at hr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr
      (fun j => (hf j).1.le) (fun j => (hf j).2.le)
  constructor
  · choose f hf he using fun j => exists_hasDerivAt_eq_slope (X j).eval (X j).derivative.eval
      ((h₁ j).1.trans (h₁ j).2) (X j).continuous.continuousOn (fun s _ => (X j).hasDerivAt s)
    refine (hx f t (h₂ hf)).2.1.congr fun j => ?_
    rw [he j,show t+w j-(t-w j)=2*w j by ring]
  choose f hf he using fun j => ON.rolle (f:=(X j).eval) (f₁:=(X j).derivative.eval)
    (f₂:=(X j).derivative.derivative.eval) (h₁ j)
    (fun s _ => (X j).hasDerivAt s) (fun s _ => (X j).derivative.hasDerivAt s)
  refine (hx f t (h₂ hf)).2.2.congr fun j => ?_
  have hh := he j
  rw [chord,show t+w j-(t-w j)=2*w j by ring,
    show t+w j-t=w j by ring,show t-(t-w j)=w j by ring] at hh
  have := hw j
  field_simp at hh ⊢
  apply mul_left_cancel₀ this.ne'
  linarith only [hh]

end Planar.OQ
