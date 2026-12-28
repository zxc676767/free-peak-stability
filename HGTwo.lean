import HGOverlap

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

variable {f g : Space (m+2) → ℝ}

/-- Two separated positive levels cannot be simultaneously approximated by a
free-peak gauge at order o(c). No restrictions on its vertex or shape. -/
theorem two (hf : Law s f) (hg : Law s g)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (he : BL.mean g = Center.mu (m+2) s)
    (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hbox : ∀ y>0, level f y = HB.box (m+1) c (T s y))
    (hy : y ∈ Ioo (1:ℝ) 2) (hy' : y' ∈ Ioo (3:ℝ) 4) (hreg : M f * Real.exp (-y) ≠ M g) :
    coeff m s*c ≤ delta (level f y) {x | M f*Real.exp (-y) ≤ g x} +
      delta (level f y') {x | M f*Real.exp (-y') ≤ g x} := by
  rw [hbox y (zero_lt_one.trans hy.1),hbox y' (by linarith only [hy'.1])]
  have hmg := hg.M_eq.1
  have hmf := hf.M_eq.1
  rcases lt_or_gt_of_ne hreg with hh|hh
  · obtain ⟨z,K,hK,h0,_,hG⟩ := (TD.gauges (by omega) hs hmg).mp ⟨hg,rfl,he⟩
    let τ := Real.log (M g) - Real.log (M f)
    have hshift (t : ℝ) : M f * Real.exp (-t) = M g * Real.exp (-(τ+t)) := by
      rw [neg_add,Real.exp_add,← mul_assoc]
      have hx : M g * Real.exp (-τ) = M f := by
        rw [show -τ = Real.log (M f) - Real.log (M g) by unfold τ;ring,Real.exp_sub,
          Real.exp_log hmf,Real.exp_log hmg,mul_div_cancel₀ _ hmg.ne']
      rw [hx]
    have hτ : 0 < τ+y := by
      rw [hshift y] at hh
      have ht : Real.exp (-(τ+y)) < 1 := (mul_lt_mul_left hmg).mp (by simpa using hh)
      linarith only [Real.exp_lt_one_iff.mp ht]
    have hle : τ+y ≤ τ+y' := by linarith only [hy.2,hy'.1]
    have hp := T_pos s hτ
    have hd := (T_strict s).monotone hle
    have hlevel (t : ℝ) (ht : 0 < τ+t) :
        {x | M f*Real.exp (-t) ≤ g x} = shell K z (T s (τ+t)) := by
      ext x
      rw [mem_setOf_eq,hshift t]
      exact (show M g * Real.exp (-(τ+t)) ≤ g x ↔ _ from
        (congrArg (fun F => M g * Real.exp (-(τ+t)) ≤ F x) hG).to_iff.trans
          (TD.level_gauge hmg hK h0 ht))
    rw [hlevel y hτ,hlevel y' (hτ.trans_le hle)]
    exact (box_contracted hc hc' hy hy' (div_pos hp (hp.trans_le hd))
      ((div_le_one (hp.trans_le hd)).mpr hd) _).trans
        (contraction (box_compact _ _ _) (box_compact _ _ _) hK z hp hd)
  have hempty : {x | M f*Real.exp (-y) ≤ g x} = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    exact fun x hx => (not_le.mpr hh) ((show M f*Real.exp (-y) ≤ g x from hx).trans (hg.M_eq.2 x))
  rw [hempty,delta_empty]
  exact (empty_bound hc hc' hy hy').trans (le_add_of_nonneg_right (delta_nn ..))

end Planar.HG
