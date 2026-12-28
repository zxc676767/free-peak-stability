import OULayers
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OU
open Dimension NI ND NP NJ OQ ON
variable {n m : ℕ} {A B K D : Set (Space n)} {p : Dual n}
  {X Y Z W : Set (Space (m+2))} {x t a b τ r c : ℝ}

variable {P R : Polynomial ℝ}
private theorem agree (P : Polynomial ℝ) (F : ℝ → ℝ) (u : ℝ)
    (hh : ∀ y∈Icc (0:ℝ) 1, P.eval y=F y)
    (ht : t∈Icc (0:ℝ) 1) (hf : HasDerivAt F u t) : P.derivative.eval t=u := by
  have ha := uniqueDiffOn_Icc_zero_one t ht
  exact (((P.hasDerivAt t).hasDerivWithinAt).derivWithin ha).symm.trans
    ((hf.hasDerivWithinAt.congr_of_mem hh ht).derivWithin ha)

private theorem slope (s r : ℝ) (ht : 0<1+s*t) :
    HasDerivAt (fun z : ℝ => r*z/(1+s*z)) (r/(1+s*t)^2) t := by
  have h := ((hasDerivAt_id' t).const_mul r).div
    (((hasDerivAt_id' t).const_mul s).const_add 1) ht.ne'
  convert h using 1
  ring

/-- First and second jets under a positive affine homothety and the
associated fractional-linear parameter change. -/
theorem reparam {s : ℝ}
    (h : ∀ t∈Icc (0:ℝ) 1, P.eval t=(1+s*t)^(m+2)*R.eval (r*t/(1+s*t)))
    (hp : ∀ t∈Icc (0:ℝ) 1, 0<1+s*t) :
    P.derivative.eval 0 = ((m+2:ℕ):ℝ)*s*R.eval 0+r*R.derivative.eval 0 ∧
    P.derivative.derivative.eval 0 =
      ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)*s^2*R.eval 0 +
      2*((m+1:ℕ):ℝ)*s*r*R.derivative.eval 0+r^2*R.derivative.derivative.eval 0 := by
  let w := fun t => r*t/(1+s*t)
  have h₀ : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ (t) (ht : t∈Icc (0:ℝ) 1) :
      P.derivative.eval t = ((m+2:ℕ):ℝ)*s*(1+s*t)^(m+1)*R.eval (w t) +
        r*(1+s*t)^m*R.derivative.eval (w t) := by
    apply agree P _ _ h ht
    have hl := (((hasDerivAt_id' t).const_mul s).const_add 1).pow (m+2)
    have hr := (R.hasDerivAt (w t)).comp t (slope s r (hp t ht))
    convert hl.mul hr using 1
    dsimp only [Function.comp_apply,w]
    have ha := hp t ht
    rw [pow_succ _ (m+1),pow_succ _ m]
    field_simp
    ring
  have h₂ := ((hasDerivAt_id' (0:ℝ)).const_mul s).const_add 1
  have h₃ := slope s r (hp 0 h₀)
  have h₄ := (((h₂.pow (m+1)).const_mul (((m+2:ℕ):ℝ)*s)).mul
    ((R.hasDerivAt (w 0)).comp 0 h₃)).add (((h₂.pow m).const_mul r).mul
      ((R.derivative.hasDerivAt (w 0)).comp 0 h₃))
  refine ⟨by simpa [w] using h₁ 0 h₀,?_⟩
  apply agree P.derivative _ _ h₁ h₀
  convert h₄ using 1
  simp only [w,Function.comp_apply,mul_zero,zero_div,add_zero,one_pow,div_one]
  push_cast
  ring

end Planar.OU