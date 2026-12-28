import FPBase
import MTInterchange
import HDGamma

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FP
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}

abbrev I := Ioi (0:ℝ)

theorem dom : MT.Dom I :=
  ⟨⟨1,show (0:ℝ)<1 from one_pos⟩,fun _ h => h,fun _ h _ => h,isOpen_Ioi⟩

def raw (R : ℝ → ℝ) (n : ℕ) := ∫ t in I, HD.w n t * R t
def cap (n : ℕ) (a : ℝ) := MT.H I (HD.w n) a
def bias (R : ℝ → ℝ) := 2*raw R 0 - raw R 1
def cost (R : ℝ → ℝ) := 4*raw R 1 - 2*raw R 0 - raw R 2

theorem w_next (n : ℕ) (t : ℝ) : HD.w n t * t = HD.w (n+1) t := by
  rw [HD.w_exp,mul_comm]

theorem weighted (n : ℕ) : IntegrableOn (fun t => (1+t)*|HD.w n t|) I := by
  apply ((HD.w_int n).add (HD.w_int (n+1))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : 0 < t := ht
  have hw : 0 ≤ HD.w n t := by unfold HD.w;positivity
  simp only [HD.w_exp,abs_of_nonneg hw,add_mul,one_mul,Pi.add_apply]

theorem raw_int (h : MT.Adm I R) (n : ℕ) :
    IntegrableOn (fun t => HD.w n t * R t) I := by
  obtain ⟨C,hC,hb⟩ := h.bound dom
  refine ((weighted n).const_mul C).mono' (((HD.w_cont _).continuousOn.mul (h.cont dom)).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.nn _ ht),← mul_assoc,mul_comm (C*_)]
  exact mul_le_mul_of_nonneg_left (hb _ ht) (abs_nonneg _)

theorem raw_add (hr : MT.Adm I R) (hs : MT.Adm I S) (n : ℕ) :
    raw (R+S) n = raw R n+raw S n := by
  simp only [raw,Pi.add_apply,mul_add]
  exact integral_add (raw_int hr n) (raw_int hs n)

theorem cap_eq (n : ℕ) (ha : 0 ≤ a) :
    cap n a = HD.G (n+1) a + a * HD.H n a := by
  unfold cap MT.H I
  rw [← Ioc_union_Ioi_eq_Ioi ha]
  have hl : EqOn (fun t => HD.w n t * min t a) (HD.w (n+1)) (Ioc 0 a) :=
    fun _ ht => by dsimp; rw [min_eq_left ht.2,w_next]
  have hu : EqOn (fun t => HD.w n t * min t a) (fun t => a*HD.w n t) (Ioi a) :=
    fun _ ht => by dsimp; rw [min_eq_right (le_of_lt ht),mul_comm]
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((HD.w_int_G _ _).congr_fun hl.symm measurableSet_Ioc)
      ((HD.w_int_H n ha).const_mul a |>.congr (hu.symm.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioi))),
      setIntegral_congr_fun measurableSet_Ioc hl,setIntegral_congr_fun measurableSet_Ioi hu,
      integral_const_mul]
  rfl

theorem cap_values (ha : 0 ≤ a) :
    cap 0 a = 1-Real.exp (-a) ∧
    2*cap 0 a - cap 1 a = a*Real.exp (-a) ∧
    4*cap 1 a - 2*cap 0 a - cap 2 a = Real.exp (-a)*a^2 := by
  have hc (k : ℕ) := eq_sub_of_add_eq (HD.G_add_H k ha)
  simp only [cap_eq _ ha,hc,HD.H_closed _ ha]
  norm_num [HD.S,Finset.sum_range_succ,Nat.factorial]
  exact ⟨by ring,by ring,by ring⟩

end Planar.FP
