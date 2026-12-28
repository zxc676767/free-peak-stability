import YPBase

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YD
open Dimension NP NJ OP HG
variable {n : ℕ} {A S W : ℕ → Set (Space n)} {D k : ℕ → ℝ}
  {u B : ℝ} {F : Dir n → ℝ}

theorem l1 {A W : Set (Space n)} {d : ℝ} (hn : 0<n) (hd : 0<d)
    (ha : PR.Solid A) (ha₀ : 0∈interior A)
    (hw : PR.Solid W) (hw₀ : 0∈interior W) :
    Integrable (YP.radial A W d) (σ n) ∧
      (∫ ω, |YP.radial A W d ω| ∂σ n)=HG.delta W A/d :=
  ⟨YP.radial_int hn ha ha₀ hw hw₀ d,YP.radial_abs hn ha ha₀ hw hw₀ hd⟩

private theorem transfer {p q e : ℕ → ℝ} {M : ℝ}
    (hk : Tendsto k atTop (𝓝 u)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, |p j-q j|≤e j ∧ |q j|≤M) :
    Tendsto (fun j => k j*p j-u*q j) atTop (𝓝 0) := by
  have ht := (hk.abs.mul he).add ((hk.sub_const u).abs.mul_const M)
  rw [mul_zero,sub_self,abs_zero,zero_mul,zero_add] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [h] with j hj
  rw [Real.norm_eq_abs,show k j*p j-u*q j=k j*(p j-q j)+(k j-u)*q j by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hj.1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hj.2 (abs_nonneg _))

/-- Replacing one angular variation by its strong limit is valid against
a moving comparison body with only an integral bound. -/
theorem compare (hn : 0<n) (hd : ∀ j,0<D j)
    (ha : ∀ᶠ j in atTop, PR.Solid (A j) ∧ 0∈interior (A j))
    (hs : ∀ᶠ j in atTop, PR.Solid (S j) ∧ 0∈interior (S j))
    (hw : ∀ᶠ j in atTop, PR.Solid (W j) ∧ 0∈interior (W j))
    (hk : Tendsto k atTop (𝓝 u))
    (hB : ∀ᶠ j in atTop, HG.delta (W j) (A j)/D j ≤ B)
    (ht : YR.Strong (fun j ω => (power (S j) ω-power (A j) ω)/((n:ℝ)*D j)) F) :
    Tendsto (fun j => k j*(HG.delta (S j) (W j)/D j)-
      u*(∫ ω, |F ω-YP.radial (A j) (W j) (D j) ω| ∂σ n)) atTop (𝓝 0) ∧
    Tendsto (fun j => k j*((volume.real (S j)-volume.real (W j))/D j)-
      u*(∫ ω, F ω-YP.radial (A j) (W j) (D j) ω ∂σ n)) atTop (𝓝 0) := by
  let R := fun j => YP.radial (A j) (W j) (D j)
  let V := fun j => YP.radial (A j) (S j) (D j)
  let M := (∫ ω, |F ω| ∂σ n)+B
  have hb : ∀ᶠ j in atTop, Integrable (R j) (σ n) ∧ (∫ ω, |F ω-R j ω| ∂σ n)≤M := by
    filter_upwards [ha,hw,hB] with j hj hj' hj''
    obtain ⟨hi,hv⟩ := l1 hn (hd j) hj.1 hj.2 hj'.1 hj'.2
    refine ⟨hi,?_⟩
    have hx := hv.trans_le hj''
    refine le_trans ?_ (add_le_add (le_refl _) hx)
    rw [←integral_add ht.lim.abs hi.abs]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (ht.lim.abs.add hi.abs) ?_
    filter_upwards with ω
    exact abs_sub ..
  have hm (j : ℕ) (h : Integrable (R j) (σ n)) :
      Integrable (fun ω => F ω-YP.radial (A j) (W j) (D j) ω) (σ n) := ht.lim.sub h
  have he (j : ℕ) (ω : Dir n) :
      YP.radial (W j) (S j) (D j) ω-(F ω-R j ω)=V j ω-F ω := by
    unfold V R YP.radial
    ring
  constructor
  · refine transfer (M:=M) hk ht.error ?_
    filter_upwards [hb,hs,hw,ht.seq] with j hj hj' hj'' hi
    obtain ⟨hg,hv⟩ := l1 hn (hd j) hj''.1 hj''.2 hj'.1 hj'.2
    refine ⟨?_,(abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)).trans_le hj.2⟩
    rw [←hv,←integral_sub hg.abs (hm j hj.1).abs]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) (hi.sub ht.lim).abs ?_)
    filter_upwards with ω
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (congrArg abs (he j ω))
  refine transfer (M:=M) hk ht.error ?_
  filter_upwards [hb,hs,hw] with j hj hj' hj''
  have hg := YP.radial_int hn hj''.1 hj''.2 hj'.1 hj'.2 (D j)
  refine ⟨?_,abs_integral_le_integral_abs.trans hj.2⟩
  rw [←YP.radial_mass hn hj''.1 hj''.2 hj'.1 hj'.2 (D j),
    ←integral_sub hg (hm j hj.1)]
  refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae ?_)
  filter_upwards with ω
  exact congrArg abs (he j ω)

end Planar.YD
