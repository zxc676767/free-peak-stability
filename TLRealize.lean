import TLIdentity
import BLRealize

/-! The normalized truncated models are realized by densities at any
fixed peak. The endpoint a=0 corresponds to the uniform profile. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.TL
open Ref CX BP ND Dimension
variable {n : ℕ} {s a b t y m : ℝ} {f : Space n → ℝ}

def shape (s a : ℝ) := if a = 0 then (fun _ : ℝ => (1:ℝ)) else BP.low s a

theorem shape_arc (ha : a ∈ insert 0 (BP.interval s)) : Arc s (shape s a) := by
  rcases ha with rfl|ha
  · rw [shape,if_pos rfl]
    exact constant_arc s one_pos
  rw [shape,if_neg ha.1.ne']
  exact low_arc s ha.1

theorem shape_pow (ha : a ∈ insert 0 (BP.interval s)) (hy : 0 < y) (n : ℕ) :
    shape s a y ^ n = TF.clip n a (Ref.T s y) := by
  rcases ha with rfl|ha
  · simp [shape,TF.clip]
  rw [shape,TF.clip,if_neg ha.1.ne',if_neg ha.1.ne',BP.low]
  rcases le_total (Ref.T s y) a with h|h
  · rw [min_eq_left h,min_eq_left (pow_le_pow_left₀ (T_pos s hy).le h _)]
  rw [min_eq_right h,min_eq_right (pow_le_pow_left₀ ha.1.le h _)]

theorem clip_mass (ha : a ∈ insert 0 (BP.interval s)) (n : ℕ) :
    TF.mass (BP.interval s) (MT.weight s) (TF.clip n a) = BP.moment n (shape s a) 0 := by
  rw [TF.mass,MT.weighted,moment]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [shape_pow ha hy,pow_zero,mul_one,mul_comm]

theorem shape_iff (h : Law s f) (hn : 0 < n) (ha : a ∈ insert 0 (BP.interval s)) :
    BL.ProfileOf f (shape s a) ↔ EqOn (fun t => BP.radius s f t ^ n)
      (TF.U (BP.interval s) n (MT.weight s) a) (BP.interval s) := by
  have e (y : ℝ) : BP.radius s f (Ref.T s y)^n =
      M f * volume.real (level f y) := by rw [radius_power h hn,K_T]
  have u (y : ℝ) (hy : 0 < y) : TF.U (BP.interval s) n (MT.weight s) a (Ref.T s y) =
      shape s a y ^ n / BP.moment n (shape s a) 0 := by
    rw [TF.U,clip_mass ha,shape_pow ha hy]
  constructor
  · intro hp t ht
    obtain ⟨y,hy,rfl⟩ := reach ht.1 ht.2
    exact (e y).trans ((hp _ hy).trans (u y hy).symm)
  intro he y hy
  exact (e y).symm.trans ((he (MT.T_mem s hy)).trans (u y hy))

theorem realize (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m)
    (ha : a ∈ insert 0 (BP.interval s)) :
    ∃ f : Space n → ℝ, Law s f ∧ M f = m ∧
      EqOn (fun t => BP.radius s f t ^ n) (TF.U (BP.interval s) n (MT.weight s) a)
        (BP.interval s) := by
  obtain ⟨f,hf,hM,hp,_⟩ := BL.realize hn hs hm (shape_arc ha)
  exact ⟨f,hf,hM,(shape_iff hf hn ha).mp hp⟩

end Planar.TL
