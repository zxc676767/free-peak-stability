import JGMoments
import JGSupport
import JHBound

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

def meanS (h : k ≤ n) := ∫ x, S k x ∂law h
def cS (h : k ≤ n) (x : Vec k) := S k x - meanS h
def varS (h : k ≤ n) := ∫ x, cS h x ^ 2 ∂law h
def loss (n k : ℕ) := (k:ℝ)*(n-k)*(2*n+1)/(n^2*(n+1))*d n
def mainTerm (n k : ℕ) := (k:ℝ)-δ n*k^2/n

theorem cS_two (hn : 0 < n) (h : k ≤ n) : Integrable (fun x => cS h x ^ 2) (law h) ∧
    varS h = (∫ x, S k x^2 ∂law h) - meanS h^2 := by
  letI := law_prob hn h
  have he : (fun x => cS h x ^ 2) =
      (fun x => S k x ^ 2 - (2*meanS h)*S k x + meanS h ^ 2) := by ext;unfold cS;ring
  have hi := S_power_int hn h 2
  have hj := (sum_int hn h).const_mul (2*meanS h)
  rw [varS,he]
  refine ⟨(hi.sub hj).add (integrable_const _),?_⟩
  erw [integral_add (hi.sub hj) (integrable_const _),integral_sub hi hj,
    integral_const_mul, integral_const,measureReal_univ_eq_one,one_smul]
  unfold meanS
  ring

theorem varS_beta (hk : 0 < k) (h : k ≤ n) :
    varS h = (k:ℝ)*(n-k)/(n^2*(n+1)) * (∫ z, S n z ^ 2 ∂JH.cond n) +
      (k:ℝ)^2/n^2 * ((∫ z, S n z ^ 2 ∂JH.cond n) - (∫ z, S n z ∂JH.cond n)^2) := by
  have hn := hk.trans_le h
  rw [(cS_two hn h).2,law_second hk h,meanS,law_first hk h]
  field_simp
  ring

theorem varS_formula (hk : 0 < k) (h : k ≤ n) :
    varS h = mainTerm n k - loss n k := by
  have hn := hk.trans_le h
  rw [(cS_two hn h).2,law_second hk h,meanS,law_first hk h,
    JH.mean hn,JH.second hn,mainTerm,loss,δ]
  field_simp
  ring

theorem loss_nn (hn : 0 < n) (h : k ≤ n) : 0 ≤ loss n k := by
  have hh : (0:ℝ) ≤ n-k := sub_nonneg.mpr (by exact_mod_cast h)
  have hp := d_pos hn
  unfold loss
  positivity

theorem varS_le (hk : 0 < k) (h : k ≤ n) : varS h ≤ k := by
  have hn := hk.trans_le h
  rw [varS_formula hk h,mainTerm]
  have hp := (δ_mem hn).1
  exact (sub_le_self _ (loss_nn hn h)).trans (sub_le_self _ (by positivity))

theorem loss_le (hk : 0 < k) (h : k ≤ n) : loss n k ≤ 2*Real.sqrt k := by
  have hn := hk.trans_le h
  have hk' : (0:ℝ) < k := by positivity
  have hn' : (0:ℝ) < n := by positivity
  have hm : Real.sqrt k ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h)
  unfold loss
  refine le_trans (b:=((2:ℝ)*k/n)*d n) ?_ ?_
  · apply mul_le_mul_of_nonneg_right _ (d_pos hn).le
    rw [div_le_div_iff₀ (by positivity) hn']
    nlinarith only [mul_nonneg (mul_nonneg hk'.le hn'.le) (show 0 ≤ n + 2*(k:ℝ)*n + k by positivity)]
  refine (mul_le_mul_of_nonneg_left (d_le hn) (by positivity : (0:ℝ) ≤ 2*k/n)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hn']
  nlinarith only [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ Real.sqrt k*Real.sqrt n),
    congrArg (fun t => t*Real.sqrt n) (Real.sq_sqrt hk'.le),
    congrArg (fun t => Real.sqrt k*t) (Real.sq_sqrt hn'.le)]

end Planar.JG
