import XYResult
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XW
open Ref BP LB XY
variable {s y t c x b a u v k g p : ℝ} {U V : ℝ → ℝ}
attribute [local instance] LB.unit_prob


theorem active (hs : 0<1+2*s) (hq : QData s U V)
    (hp : LX.Peak U V c) (hx : x∈Ioo (-1:ℝ) 1)
    (hm : U c ≤ U x) (h : U (-x)*V (-x) ≤ U x^2) :
    U c^2=U (-c)*V (-c) := by
  letI := ν_prob hs
  have he := (OK.at_peak hs (OK.left hs) hq hp).2.1
  have ha := hp.1
  have hh : 0<U c := hp.2.1.trans_eq he
  have hl : U c ≤ Real.sqrt (U (-c)*V (-c)) := he.symm.le.trans (min_le_right ..)
  obtain ⟨⟨_,hf⟩,⟨_,hg⟩⟩ := hq
  have hc : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg ha.2,by linarith only [ha.1]⟩
  have hu := (Real.le_sqrt hh.le
    (mul_pos (HP.quantile_pos hf hc) (HP.quantile_pos hg hc)).le).mp hl
  refine le_antisymm hu (le_of_not_gt ?_)
  intro hs'
  have hne : c≠x := by rintro rfl;exact not_le_of_gt hs' h
  have hd : ContinuousOn U (Ioo (-1:ℝ) 1) := by
    simpa only [interior_Icc] using hf.strict.concaveOn.continuousOn_interior
  have hd' : ContinuousOn V (Ioo (-1:ℝ) 1) := by
    simpa only [interior_Icc] using hg.strict.concaveOn.continuousOn_interior
  let z := fun a : ℝ => (1-a)*c+a*x
  have ht : Tendsto z (𝓝[>] (0:ℝ)) (𝓝 c) := by
    have ht₀ : Continuous z := by unfold z;fun_prop
    simpa [z] using ht₀.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  have ht₁ := ((hd.continuousAt (isOpen_Ioo.mem_nhds hc)).tendsto.comp ht.neg).mul
    ((hd'.continuousAt (isOpen_Ioo.mem_nhds hc)).tendsto.comp ht.neg)
  obtain ⟨a,hab,ha',hi,hprod⟩ := ((ht.eventually (isOpen_Ioo.mem_nhds ha)).and
    (eventually_mem_nhdsWithin.and ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t<1 from mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds zero_lt_one)).and
     (ht₁.eventually_const_lt hs')))).exists
  have ha₀ : 0<a := ha'
  have hstrict := hf.strict.2 (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hx) hne
    (sub_pos.mpr hi) ha₀ (sub_add_cancel _ _)
  simp only [smul_eq_mul] at hstrict
  have h₁ : U c < U (z a) := by
    unfold z
    exact lt_of_le_of_lt (by linarith only [mul_le_mul_of_nonneg_left hm ha₀.le]) hstrict
  have h₂ : U c < Real.sqrt (U (-z a)*V (-z a)) := Real.lt_sqrt_of_sq_lt hprod
  have hv : U c < FG.objective U V (z a) := lt_min h₁ h₂
  exact not_le_of_gt hv ((hp.2.2 (Ioo_subset_Icc_self hab)).trans_eq he)

end Planar.XW
