import BBCMixed
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBC
open Dimension ND NP NJ OQ ON
variable {m : ℕ} {A B C D K : Set (Space (m+2))} {k : ℝ}


theorem M_nonneg (hk : PR.Solid K) (ha : PR.Solid A) (hb : PR.Solid B)
    (he : ∀ p, supVal A p ≤ supVal B p) : 0 ≤ M K A B := by
  have ht : Tendsto shrink atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨shrink_lim,Eventually.of_forall fun j => (shrink_in j).1.ne'⟩
  let P := path K B - path K A
  have h₀ : P.eval 0=0 := by rw [show P=path K B-path K A from rfl,
    Polynomial.eval_sub,OQ.start hk hb,OQ.start hk ha,sub_self]
  have h₁ := (P.hasDerivAt 0).tendsto_slope_zero.comp ht
  simp only [Function.comp_def,h₀,smul_eq_mul,zero_add,sub_zero,inv_mul_eq_div] at h₁
  have hh : 0≤P.derivative.eval 0 := by
    refine ge_of_tendsto h₁ (Eventually.of_forall fun j => ?_)
    have hv := Ioo_subset_Icc_self (shrink_in j)
    apply div_nonneg _ hv.1
    rw [show P=path K B-path K A from rfl,Polynomial.eval_sub,OQ.value hk hb hv,OQ.value hk ha hv]
    apply sub_nonneg.mpr
    apply measureReal_mono _ (stable hk hb hv).compact.measure_lt_top.ne
    apply subset_support (stable hk ha hv) (stable hk hb hv)
    intro p
    rw [support hk ha hv,support hk hb hv]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (he p) hv.1) _
  have hv := hk.pos
  apply div_nonneg _ (show 0≤((m+2:ℕ):ℝ)*volume.real K by positivity)
  simpa only [P,Polynomial.derivative_sub,Polynomial.eval_sub] using hh

theorem add_read (hk : PR.Solid K) (ha : PR.Solid A) (ht : 0<k) (p : Dual (m+2)) :
    supVal (A+k • K) p=supVal A p + k * supVal K p := by
  simpa only [one_smul,one_mul] using OU.layer_support ha hk zero_le_one ht p

theorem clip_above (hk : PR.Solid K) (ha : PR.Solid A) (hb : PR.Solid B) (ht : 0<k) :
    ∃ C D E : Set (Space (m+2)), PR.Solid C ∧ PR.Solid D ∧ PR.Solid E ∧
      (∀ p, supVal D p - supVal C p = min (supVal B p - supVal A p) (k*supVal K p)) ∧
      (∀ p, supVal C p - supVal E p = max (supVal B p - supVal A p - k*supVal K p) 0) ∧
      0 ≤ M K E C ∧ M K C D = M K A B - M K E C ∧
      Q K C D ≤ Q K A B + 2*(k - M K A B + M K E C)*M K E C := by
  let E := A+k • K
  let D := B+k • K
  let C := YK.upper E B
  have he : PR.Solid E := sum_solid ha (solid_scaled hk ht)
  have hd : PR.Solid D := sum_solid hb (solid_scaled hk ht)
  have hc : PR.Solid C := YK.solid he hb
  have h₁ : ∀ p, supVal E p=supVal A p+k*supVal K p := add_read hk ha ht
  have h₂ : ∀ p, supVal D p=supVal B p+k*supVal K p := add_read hk hb ht
  have h₃ : ∀ p, supVal C p=max (supVal E p) (supVal B p) := YK.sup_upper he hb
  obtain ⟨hm,hq⟩ := shift_right hk hb ha he ht h₁
  obtain ⟨hm',hq'⟩ := shift_right hk hc hb hd ht h₂
  have hr : M K B C = k-M K A B + M K E C := by
    rw [show M K B C=M K B E+M K E C by simp only [M,OQ.linear];ring,hm]
    simp only [M,OQ.linear]
    ring
  refine ⟨C,D,E,hc,hd,he,?_,?_,M_nonneg hk he hc (fun p => by rw [h₃];exact le_max_left _ _),?_,?_⟩
  · intro p
    rw [h₂,h₃,h₁]
    rcases le_total (supVal A p+k*supVal K p) (supVal B p) with h|h
    · rw [max_eq_right h,min_eq_right (by linarith only [h])]
      ring
    rw [max_eq_left h,min_eq_left (by linarith only [h])]
    ring
  · intro p
    rw [h₃,h₁]
    rcases le_total (supVal A p+k*supVal K p) (supVal B p) with h|h
    · rw [max_eq_right h,max_eq_left (by linarith only [h])]
      ring
    rw [max_eq_left h,max_eq_right (by linarith only [h]),sub_self]
  · rw [hm',show M K C B= -M K B C by simp only [M,OQ.linear];ring,hr]
    ring
  have hs := disjoint_energy hk he hb hc h₃
  rw [Q_symm K he hb,hq,Q_symm K hb ha,hr] at hs
  rw [hq',Q_symm K hc hb]
  linarith only [hs,OQ.positive hk he hc]

end Planar.BBC