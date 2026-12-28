import YRVariable
import YJData

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YP
open Dimension NP NJ OP HG Ref
variable {n : ℕ} {R : Dir n → ℝ} {A W U : Set (Space n)}
  {S H B : ℕ → Set (Space n)} {D : ℕ → ℝ} {d u v c y s : ℝ}
variable {F G : Dir n → ℝ} {V : ℕ → Dir n → ℝ}

def radial (A W : Set (Space n)) (d : ℝ) (ω : Dir n) :=
  (power W ω-power A ω)/((n:ℝ)*d)

def up (R : Dir n → ℝ) (A W : Set (Space n)) (d : ℝ) :=
  ∫ ω, if 0≤R ω then radial A W d ω else 0 ∂σ n

def down (R : Dir n → ℝ) (A W : Set (Space n)) (d : ℝ) :=
  ∫ ω, if 0≤R ω then 0 else radial A W d ω ∂σ n

def support (n : ℕ) (s c P Q u v y : ℝ) :=
  (YH.sign n s c y-c)*(((T s y)⁻¹-YH.q n s)*P-u) +
  (-YH.sign n s (-c) y-c)*(-((T s y)⁻¹-YH.q n s)*Q-v)


def pick (R F : Dir n → ℝ) (ω : Dir n) := if 0≤R ω then F ω else 0
def skip (R F : Dir n → ℝ) (ω : Dir n) := if 0≤R ω then 0 else F ω

theorem pick_int (hR : Integrable R (σ n)) (hF : Integrable F (σ n)) :
    Integrable (pick R F) (σ n) := by
  have hm := hR.aemeasurable
  refine (hF.indicator (measurableSet_le (measurable_const (a:=(0:ℝ))) hm.measurable_mk)).congr ?_
  filter_upwards [hm.ae_eq_mk] with ω hω
  simp only [indicator,mem_setOf,pick,hω]

theorem skip_int (hR : Integrable R (σ n)) (hF : Integrable F (σ n)) :
    Integrable (skip R F) (σ n) := by
  refine (hF.sub (pick_int hR hF)).congr ?_
  filter_upwards with ω
  simp only [Pi.sub_apply,pick,skip]
  split <;> simp

theorem pick_add (hR : Integrable R (σ n)) (hF : Integrable F (σ n)) :
    (∫ ω, pick R F ω ∂σ n)+(∫ ω, skip R F ω ∂σ n)=∫ ω, F ω ∂σ n := by
  rw [←integral_add (pick_int hR hF) (skip_int hR hF)]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [pick,skip]
  split <;> simp

theorem pick_strong (hR : Integrable R (σ n)) (ht : YR.Strong V F) :
    YR.Strong (fun j => pick R (V j)) (pick R F) := by
  refine ⟨ht.seq.mono (fun _ hj => pick_int hR hj),pick_int hR ht.lim,?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ?_ ht.error
  filter_upwards [ht.seq] with j hj
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hj.sub ht.lim).abs ?_
  filter_upwards with ω
  simp only [Pi.sub_apply,pick]
  split
  · exact le_rfl
  simp only [sub_zero,abs_zero,abs_nonneg]

theorem skip_strong (hR : Integrable R (σ n)) (ht : YR.Strong V F) :
    YR.Strong (fun j => skip R (V j)) (skip R F) := by
  refine (ht.sub (pick_strong hR ht)).congr (Eventually.of_forall fun j ω => ?_)
    (fun ω => ?_) <;> simp only [pick,skip] <;> split <;> simp

theorem radial_int (hn : 0<n) (ha : PR.Solid A) (ha₀ : 0∈interior A)
    (hw : PR.Solid W) (hw₀ : 0∈interior W) (d : ℝ) :
    Integrable (radial A W d) (σ n) :=
  ((power_mass hn hw hw₀).1.sub (power_mass hn ha ha₀).1).div_const _

theorem radial_abs (hn : 0<n) (ha : PR.Solid A) (ha₀ : 0∈interior A)
    (hw : PR.Solid W) (hw₀ : 0∈interior W) (hd : 0<d) :
    (∫ ω, |radial A W d ω| ∂σ n) = HG.delta W A/d := by
  have hp : 0<(n:ℝ)*d := by positivity
  simp only [radial,abs_div,abs_of_pos hp]
  rw [integral_div,QC.gap hn hw hw₀ ha ha₀,←div_div]

theorem radial_mass (hn : 0<n) (ha : PR.Solid A) (ha₀ : 0∈interior A)
    (hw : PR.Solid W) (hw₀ : 0∈interior W) (d : ℝ) :
    (∫ ω, radial A W d ω ∂σ n) = (volume.real W-volume.real A)/d := by
  obtain ⟨ha',ha''⟩ := power_mass hn ha ha₀
  obtain ⟨hw',hw''⟩ := power_mass hn hw hw₀
  unfold radial
  rw [integral_div,integral_sub hw' ha',ha'',hw'',←sub_mul,mul_comm (n:ℝ),
    mul_div_mul_right _ _ (by positivity : (n:ℝ)≠0)]

end Planar.YP
