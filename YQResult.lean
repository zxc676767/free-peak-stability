import YQCap
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YQ
open Dimension ND Ref HG BL HI
variable {n : ℕ} {s β B c D y : ℝ} {W : ℕ → Set (Space n)}
  {G g : ℕ → Space n → ℝ} {d l b : ℕ → ℝ} {X : ℕ → Space n}

/-- The negative half-axis is negligible on the scale l d. Only the
positive-height representation of the comparison law is assumed. -/
theorem negative (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hlittle : Tendsto (fun j => (l j)^n/d j) atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j))
    (hg : ∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu n s)
    (hb : Tendsto b atTop (𝓝 β))
    (hw : ∀ᶠ j in atTop, PR.Solid (W j) ∧ volume.real (W j) ≤ B)
    (he : ∀ᶠ j in atTop, ∀ y>0, HI.slice (g j) (M (G j)) y =
      shell (W j) ((l j*d j) • X j) (T s y+2*l j+l j*d j*b j)) :
    Tendsto (fun j => ∫ y in Iic 0, XU.density (G j) (g j) (l j*d j) y) atTop (𝓝 0) := by
  let a := fun j => 2+d j*b j
  let c := fun j => 2*l j+l j*d j*b j
  have ha : Tendsto a atTop (𝓝 2) := by
    simpa only [zero_mul,add_zero] using (hd'.mul hb).const_add 2
  have heq (j) : c j=l j*a j := by unfold c a;ring
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa only [←heq,zero_mul] using hl'.mul ha
  have hu : Tendsto (fun j => -s*c j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hc.const_mul (-s)
  have ht : Tendsto (fun j => 4*B*a j^(n+1)*(l j^n/d j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((ha.pow (n+1)).const_mul (4*B)).mul hlittle
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hG] with j hj
    exact setIntegral_nonneg measurableSet_Iic fun y _ =>
      XU.density_nonneg hj (mul_pos (hl j) (hd j)) (g j) y
  filter_upwards [hG,hg,hw,he,ha.eventually_const_lt (by norm_num : (0:ℝ)<2),
    hc.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    hu.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with j hj hq hk hs' h₀ h₁ h₂
  have hp : 0≤c j := (mul_pos (hl j) h₀).le.trans_eq (heq j).symm
  have h (y : ℝ) (hy : 0<y) : slice (g j) (M (G j)) y =
      shell (W j) ((l j*d j) • X j) (T s y+c j) := by
    rw [hs' y hy,add_assoc]
  have hD := mul_pos (hl j) (hd j)
  refine (cap hn hs hj hq.1 hq.2 hk.1 hp h₁.le h₂.le h hD).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk.2 (by norm_num : (0:ℝ)≤4))
    (pow_nonneg hp (n+1))) hD.le).trans_eq ?_
  rw [heq,mul_pow,pow_succ (l j)]
  have hl₀ := hl j
  have hd₀ := hd j
  field_simp
  ring

variable {f q : Space n → ℝ}

/-- The integrated signed error on positive levels is precisely the cap. -/
theorem positive_signed (hf : Law s f) (hq : Law s q) (hD : 0<D) :
    (∫ y in Ioi 0, ZZ.signedLoss f q D y) = ∫ y in Iic 0, XU.density f q D y := by
  obtain ⟨hi,he,_⟩ := ZZ.signed_int hf hq hD
  have h := integral_add_compl (measurableSet_Ioi (a:=(0:ℝ))) hi
  have hx : EqOn (ZZ.signedLoss f q D) (fun y => -XU.density f q D y) (Iio 0) := by
    intro y hy
    change ZZ.signedLoss f q D y = -XU.density f q D y
    rw [negative_density hf hq hD hy,ZZ.signedLoss,show level f y=∅ from JGTV.no_above hf hy,
      measureReal_empty]
    ring
  rw [compl_Ioi,he,integral_Iic_eq_integral_Iio,
    setIntegral_congr_fun measurableSet_Iio hx,integral_neg] at h
  rw [integral_Iic_eq_integral_Iio]
  linarith only [h]

theorem positive_charge (hf : Law s f) (hq : Law s q) (hD : 0<D) (c : ℝ) :
    (∫ y in Ioi 0, XU.density f q D y-c*ZZ.signedLoss f q D y) =
      2*BL.tv f q/(M f*D)-(1+c)*(∫ y in Iic 0, XU.density f q D y) := by
  have hi := XU.density_int hf hq D
  have hj := (ZZ.signed_int hf hq hD).1
  have ht : (∫ y, XU.density f q D y)=2*BL.tv f q/(M f*D) := by
    unfold XU.density
    rw [integral_div,(HI.height_tv hf.M_eq.1 hf hq).2]
  rw [integral_sub hi.integrableOn (hj.const_mul c).integrableOn,integral_const_mul,
    positive_signed hf hq hD,←ht,←integral_add_compl (measurableSet_Ioi (a:=(0:ℝ))) hi,compl_Ioi]
  ring

end Planar.YQ
