import JYAverage
import TLLifted

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

def clipped (n : ℕ) (s a : ℝ) :=
  if a = 0 then Measure.dirac 0 else HR.given (U_law n s) (Iic a)

theorem clipped_loss (ha : a ∈ insert 0 (BP.interval s)) :
    Center.mu n s - (∫ t, BP.time s t ∂clipped n s a) = TL.loss n s a := by
  rcases ha with rfl|ha
  · have h : BP.time s 0 = 0 := by simpa only [T_zero] using time_T s 0
    simp [clipped,TL.loss,h]
  rw [clipped,if_neg ha.1.ne',HR.given,integral_smul_measure,ENNReal.toReal_inv,
    smul_eq_mul,TL.loss,if_neg ha.1.ne',TL.F,Measure.real,div_eq_inv_mul]

theorem clipped_density (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ha : a ∈ insert 0 (BP.interval s)) (hy : 0 < y) :
    p (clipped n s a) (BP.time s) y = TL.lifted n s a y := by
  rcases ha with rfl|ha
  · have h : BP.time s 0 = 0 := by simpa only [T_zero] using time_T s 0
    rw [TL.lifted_zero,p,clipped,if_pos rfl,tilt,
      restrict_dirac,if_pos (show (0:ℝ) ∈ {x | BP.time s x ≤ y} from h.trans_le hy.le)]
    simp [h]
  have hh : tilt (clipped n s a) (BP.time s) y =
      (TL.F n s a)⁻¹ * (normC n s * BP.low s a y ^ n) := by
    rw [← TL.cut_tilt hn hs ha hy,clipped,if_neg ha.1.ne',HR.given,tilt,tilt,
      Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_inv]
    rfl
  have hc := (tilted_exact hs).1
  have hm := BP.mass_pos (low_arc s ha.1) hs
  rw [p,hh,TL.lifted,TF.U,TL.clip_mass (mem_insert_of_mem _ ha),
    ← TL.shape_pow (mem_insert_of_mem _ ha) hy,TL.shape,if_neg ha.1.ne',
    TL.cdf_moment hn hs ha]
  field_simp
  ring

theorem full_mean (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (∫ t, BP.time s t ∂U_law n s) = Center.mu n s := by
  trans ∫ x, id x ∂(U_law n s).map (BP.time s)
  · exact (integral_map (time_meas s).aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [time_U_law hn hs,integral_map (Center.W_measurable n s).aemeasurable
    measurable_id.aestronglyMeasurable]
  exact Ref.W_mean hs

theorem model_components (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (u : ℝ) :
    (kernel s f u = U_law n s ∧ componentMean s f u = Center.mu n s ∧
      ∀ y > 0, p (kernel s f u) (BP.time s) y = p (Center.cube n) (Center.W n s) y) ∨
    ∃ a ∈ insert 0 (BP.interval s), kernel s f u = clipped n s a ∧
      Center.mu n s - componentMean s f u = TL.loss n s a ∧
      ∀ y > 0, p (kernel s f u) (BP.time s) y = TL.lifted n s a y := by
  have h : kernel s f u = U_law n s ∨
      ∃ a ∈ insert 0 (BP.interval s), kernel s f u = clipped n s a := by
    rcases components hf hn hs u with h|h|⟨a,ha,h⟩
    · exact Or.inr ⟨0,mem_insert _ _,by simp [clipped,h]⟩
    · exact Or.inl h
    · exact Or.inr ⟨a,mem_insert_of_mem _ ha,by rwa [clipped,if_neg ha.1.ne']⟩
  rcases h with he|⟨a,ha,he⟩
  · left
    refine ⟨he,by rw [componentMean,he,full_mean hn hs],fun y hy => ?_⟩
    rw [he,p,TL.U_tilt hn hs hy,ND.reference_density hs hy]
  right
  exact ⟨a,ha,he,by rw [componentMean,he,clipped_loss ha],
    fun _ hy => by rw [he,clipped_density hn hs ha hy]⟩

end Planar.JY
