import JSMom
import JSPower

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem estimate_probe (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (u v : ℝ) (hv : v≤b)
    (hl : 0<l) (hb : 0<b) (hr : l<r) (hk : 0<k)
    (hq : ∀ z ∈ Ioo l r, z ≠ u ∧ z ≠ v) :
    ∃ A > 0, ∀ {F G}, Cross s u v F G → ∀ x ∈ Ioc 0 b,
      (∀ z ∈ Ioo l r, |F x-G x| ≤ k*|F z-G z|) →
      |G x^n-F x^n| ≤ A*delta n u v F G := by
  let P := fun z => Real.exp (-z)*|q u v z|
  have hp : IntegrableOn P (Ioo l r) := by
    have hc : Continuous P := by unfold P q; fun_prop
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ha (z : ℝ) (hz : z ∈ Ioo l r) : 0<P z := by
    have h := hq z hz
    exact mul_pos (Real.exp_pos _) (abs_pos.mpr
      (mul_ne_zero (sub_ne_zero.mpr h.1) (sub_ne_zero.mpr h.2)))
  have hm : 0<∫ z in Ioo l r, P z := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ hp).mpr
    · exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hr)).trans_le
        (measure_mono fun z hz => ⟨(ha z hz).ne',hz⟩)
    exact (ae_restrict_mem measurableSet_Ioo).mono fun z hz => (ha z hz).le
  let t := min l (b/2)
  have ht0 : 0<t := lt_min hl (by positivity)
  have htb : t<b := (min_le_right _ _).trans_lt (by linarith)
  let A := (n:ℝ)*k*(T s b/T s t)^(n-1)
  have hA : 0<A := by
    have ht := T_pos s ht0
    have ht' := T_pos s hb
    dsimp [A]
    positivity
  refine ⟨_,div_pos hA hm,?_⟩
  intro F G h x hx he
  have hi := delta_int hs h.first h.second u v
  have ht : Ioo l r ⊆ Ioi (0:ℝ) := fun z hz => hl.trans hz.1
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,← integral_const_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (.of_forall fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (Eventually.of_forall fun _ h => ht h)) hA.le)
  rw [← integral_const_mul]
  apply integral_mono_ae (hp.const_mul _) ((hi.mono_set ht).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hp' : |G x^n-F x^n| ≤ A*|G z^n-F z^n| :=
    h.power hn ht0 htb hv hx.1 hx.2 ((min_le_left _ _).trans_lt hz.1) hk (he z hz)
  rw [diff,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right hp' (ha z hz).le).trans_eq (by dsimp [P];ring)

end Planar.JS
