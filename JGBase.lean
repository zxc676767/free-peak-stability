import JHBase
import QPExpo
import QPChart
import QPMarginal

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

def take (h : k ≤ n) (z : Vec n) : Vec k := fun i => z (Fin.castLE h i)
def law (h : k ≤ n) := (JH.cond n).map (take h)
def tail (n k : ℕ) (x : Vec k) := JH.F (n-k) (n-S k x)
def dens (n k : ℕ) (x : Vec k) := if 0 ≤ x then Real.exp (-(S k x)) * tail n k x / JH.F n n else 0
def var (h : k ≤ n) := QP.variance (law h) (dens n k)

theorem take_meas (h : k ≤ n) : Measurable (take h) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (Fin.castLE h i)

theorem F_mono (n : ℕ) : Monotone (JH.F n) :=
  fun _ _ h => measureReal_mono (fun _ hx => le_trans hx h)

theorem tail_meas (n k : ℕ) : Measurable (tail n k) :=
  (F_mono _).measurable.comp (measurable_const.sub (S_meas k))

theorem tail_mem (n : ℕ) (x : Vec k) : tail n k x ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one⟩

theorem dens_meas (n k : ℕ) : Measurable (dens n k) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id)
    ((((S_meas _).neg.exp).mul (tail_meas _ _)).div_const _) measurable_const

theorem dens_nn (n : ℕ) (x : Vec k) : 0 ≤ dens n k x := by
  rw [dens]
  split
  · exact div_nonneg (mul_nonneg (Real.exp_pos _).le (tail_mem _ _).1) measureReal_nonneg
  exact le_rfl

theorem take_cast (k m : ℕ) (x : Vec (k+m)) :
    take (Nat.le_add_right k m) x = (cut k m x).1 := by
  rw [cut_apply]
  rfl

theorem S_cut (x : Vec (k+m)) : S (k+m) x = S k (cut k m x).1 + S m (cut k m x).2 := by
  rw [cut_apply,S,S,S]
  exact Fin.sum_univ_add x

theorem raw_nn (k : ℕ) : ∀ᵐ x ∂raw k, 0 ≤ x :=
  ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae
    (μ:=fun _ : Fin k => CX.noise) (i:=i)).eventually CX.noise_nonneg

end Planar.JG
