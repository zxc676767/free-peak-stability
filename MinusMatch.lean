import MinusCap
import FixedRatio

/-! Simultaneous matching and uniqueness of both parameters, valid for
every positive exponent. -/
noncomputable section
open MeasureTheory Set
namespace Planar
variable {q r H a c : ℝ} {D : ℝ → ℝ}

theorem MinCandidate.params (h : MinCandidate q r H a c) (hq : 0 < q) :
    c = (1-r)/rho q (hinge a) ∧
      piM q (hinge a)/rho q (hinge a) = (1-r+H)/(1-r) := by
  have hd := rho_hinge_all_pos hq h.knot
  obtain ⟨e0,e1⟩ := h.matches hq
  refine ⟨(eq_div_iff hd.ne').mpr e0,?_⟩
  rw [← e1,← e0,mul_div_mul_left _ _ h.slope.ne']

theorem MinCandidate.knot_iff (h : MinCandidate q r H a c) (hq : 0 < q)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    piM q (hinge x)/rho q (hinge x) = (1-r+H)/(1-r) ↔ x = a := by
  rw [← (h.params hq).2]
  exact (hinge_ratio_strict hq).injOn.eq_iff ⟨hx.1.le,hx.2⟩ ⟨h.knot.1.le,h.knot.2⟩

theorem MinCandidate.unique (h : MinCandidate q r H a c) (hq : 0 < q)
    {x y : ℝ} (h' : MinCandidate q r H x y) : a = x ∧ c = y := by
  obtain rfl := (h.knot_iff hq h'.knot).mp (h'.params hq).2
  exact ⟨rfl,(h.params hq).1.trans (h'.params hq).1.symm⟩

theorem MinCandidate.value (h : MinCandidate q r H a c) (hq : 0 < q) :
    radiusW (bent a c) q = piM q (fun t => (c*hinge a t)^2) - (1-r)^2 := by
  rw [bent_auxW,auxW,rho_mul,(h.matches hq).1]

theorem minCandidate_exists_pos (hd : Radius D) (hp : Prescribed D q r H)
    (hq : 0 < q) (hh : 0 < H) : ∃ a c, MinCandidate q r H a c := by
  have hqH := hp.strict_H hd hq hh
  have hd' := (mul_pos hq hh).trans hqH
  have hv : 1 < (1-r+H)/(1-r) := (one_lt_div hd').mpr (lt_add_of_pos_right _ hh)
  have hv' : (1-r+H)/(1-r) < (q+1)/q :=
    (div_lt_div_iff₀ hd' hq).mpr (by linarith only [hqH])
  obtain ⟨a,⟨ha,he⟩,_⟩ := hinge_ratio_unique_pos hq hv hv'
  let c := (1-r)/rho q (hinge a)
  have hr := rho_hinge_all_pos hq ha
  have hc : 0 < c := div_pos hd' hr
  have h0 : c*rho q (hinge a) = 1-r := div_mul_cancel₀ _ hr.ne'
  have h1 : c*piM q (hinge a) = 1-r+H := by
    unfold c
    rw [div_mul_eq_mul_div,mul_div_assoc,he,mul_div_cancel₀ _ hd'.ne']
  have hb : Prescribed (bent a c) q r H := by
    constructor
    · rw [bent_mStar c hq ha,h0,sub_sub_cancel]
    · rw [bent_radiusH c hq ha,mul_sub,h1,h0,add_sub_cancel_left]
  exact ⟨a,c,ha,hc,matched_cap hd hq ha (hp.matching hb).1 (hp.matching hb).2,hb⟩

theorem minCandidate_exists (hd : Radius D) (hp : Prescribed D q r H)
    (hq : 0 < q) (_hu : q ≤ 1) (hh : 0 < H) : ∃ a c, MinCandidate q r H a c :=
  minCandidate_exists_pos hd hp hq hh

end Planar
