import NJLocal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

variable {U : ℕ → Set (Space n)} {H : ℕ → Space n → Space n}
   {V : Velocity n} {P : ℕ → ℝ≥0}

variable {W : Edge n} {ω : Dir n}
local notation "Ipos" => Ioi (0:ℝ)

def band (r τ : ℝ) := Ioc (r-2*τ) (r-τ)

def discrepancy (z : Space n) (V : Velocity n) (W : Edge n) (ω : Dir n) (t : ℝ) :=
  ‖W ω - V (z+t • ω.1)‖^2

def mark (K : Set (Space n)) (z : Space n) (V : Velocity n) (W : Edge n)
    (τ : ℝ) (ω : Dir n) := ∫ t in band (radius K z ω) τ, discrepancy z V W ω t

theorem mark_meas (hK : PR.Solid K) (hz : z∈interior K) (V : Velocity n)
    (W : Edge n) (τ : ℝ) : StronglyMeasurable (mark K z V W τ) := by
  let f := fun p : Dir n × ℝ => discrepancy z V W p.1 p.2
  let I := {p : Dir n × ℝ | p.2 ∈ band (radius K z p.1) τ}
  have hr : Measurable (fun p : Dir n × ℝ => radius K z p.1) :=
    (radius_c hK hz).measurable.comp measurable_fst
  have hm : MeasurableSet I :=
    (measurableSet_lt (hr.sub measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd (hr.sub measurable_const))
  have hc : Continuous (fun p : Dir n × ℝ => z+p.2 • p.1.1) := by fun_prop
  have hf : Measurable f := ((((Lp.stronglyMeasurable W).measurable.comp measurable_fst).sub
    ((Lp.stronglyMeasurable V).measurable.comp hc.measurable)).norm.pow_const 2)
  have he : mark K z V W τ = fun ω => ∫ t, I.indicator f (ω,t) := by
    funext ω
    rw [mark,← integral_indicator (show MeasurableSet (band (radius K z ω) τ) from measurableSet_Ioc)]
    rfl
  rw [he]
  exact (hf.indicator hm).stronglyMeasurable.integral_prod_right'

theorem band_int {g : Space n → ℝ} (hm : 0<m) (ha : m≤r-2*τ)
    (hi : IntegrableOn (along z g ω) Ipos)
    {f : ℝ → ℝ} (hf : Measurable f) (hp : ∀ t, 0 ≤ f t)
    (he : ∀ t∈band r τ, f t = g (z+t • ω.1)) :
    IntegrableOn f (band r τ) := by
  have hs : band r τ ⊆ Ipos := fun _ ht => lt_trans (hm.trans_le ha) ht.1
  refine ((hi.mono_set hs).integrable.const_mul (coeff n m)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=band r τ) measurableSet_Ioc] with t ht
  have hmt := ha.trans ht.1.le
  rw [Real.norm_of_nonneg (hp t),along,weight,NNReal.smul_def,
    Real.coe_toNNReal _ (pow_nonneg (hm.le.trans hmt) _),smul_eq_mul,coeff,
    le_inv_mul_iff₀ (by positivity),← he t ht]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hmt _) (hp t)

theorem mark_bound (hF : LipschitzWith L F)
    (hd : ∀ᵐ t ∂volume.restrict Ipos, DifferentiableAt ℝ F (z+t • ω.1))
    (hi : IntegrableOn (along z (cost A F) ω) Ipos)
    (hj : IntegrableOn (along z (S.indicator (diff F V)) ω) Ipos)
    (hm : 0<m) (ht : 0<τ) (ha : m≤r-2*τ)
    (h₁ : |a-r|≤τ)
    (hA : ∀ t∈Ioc 0 a, z+t • ω.1 ∈ A)
    (hs : ∀ t∈band r τ, z+t • ω.1 ∈ S) :
    IntegrableOn (discrepancy z V W ω) (band r τ) ∧
    (∫ t in band r τ, discrepancy z V W ω t) ≤
      3 * (τ * ‖F (z+a • ω.1)-W ω‖^2 +
        (τ*(3*τ*coeff n m))*rad z (cost A F) ω +
        coeff n m * rad z (S.indicator (diff F V)) ω) := by
  let d := fun t : ℝ => diff F V (z+t • ω.1)
  let I := band r τ
  let p := ‖F (z+a • ω.1)-W ω‖^2
  let q := 3*τ * (coeff n m * rad z (cost A F) ω)
  have hh (t : ℝ) (hx : t∈I) :
      discrepancy z V W ω t ≤ 3*(p+q+d t) := by
    have hmt := ha.trans hx.1.le
    have hat : t≤a := by linarith only [(abs_le.mp h₁).1,hx.2]
    have hp := ray_bound (τ:=τ) hF hd hi hm hmt hat (by linarith only [(abs_le.mp h₁).2,hx.1])
      (fun _ hy => hA _ ⟨lt_trans (hm.trans_le hmt) hy.1,hy.2⟩)
    exact (tri_sq _ (F (z+a • ω.1)) (F (z+t • ω.1)) _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hp) le_rfl) (by norm_num))
  have hc : Measurable (fun t : ℝ => z+t • ω.1) := by fun_prop
  have h₀ (t) (ht : t∈I) : d t = S.indicator (diff F V) (z+t • ω.1) :=
    (indicator_of_mem (hs t ht) (diff F V)).symm
  have hu : IntegrableOn d I := band_int hm ha hj
    (((hF.continuous.measurable.sub (Lp.stronglyMeasurable V).measurable).norm.pow_const _).comp hc)
    (fun _ => sq_nonneg _) h₀
  letI : IsFiniteMeasure (volume.restrict I) := by unfold I band;infer_instance
  have hp : IntegrableOn (fun _ : ℝ => p+q) I := integrable_const _
  have hg := (hp.integrable.add hu).const_mul (3:ℝ)
  have hs' : IntegrableOn (discrepancy z V W ω) I := by
    refine hg.mono' ((measurable_const.sub ((Lp.stronglyMeasurable V).measurable.comp hc)).norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=I) measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (by unfold discrepancy;positivity)]
    exact hh t ht
  have he := setIntegral_mono_on hs' hg measurableSet_Ioc hh
  have hI : volume.real I = τ := by
    unfold I band
    rw [Real.volume_real_Ioc,show r-τ-(r-2*τ)=τ by ring,max_eq_left ht.le]
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add hp hu,setIntegral_const,hI,smul_eq_mul] at he
  have hh' := along_bound (b:=r-τ) hm ha hj (fun x => indicator_nonneg
    (fun _ _ => sq_nonneg _) x) (f:=d) (fun _ => sq_nonneg _) h₀
  refine ⟨hs',he.trans ?_⟩
  unfold p q I band
  linarith only [hh']

end Planar.NJ

