import TLConditional
import TUDistance

/-! Paper parameters, including the uniform endpoint. The symbol F below
is the distribution function of the actual reference variable U. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.TL
open Ref CX BP ND Dimension
variable {n : ℕ} {s a t y m : ℝ} {f : Space n → ℝ}

def b (n : ℕ) (s a : ℝ) :=
  if a = 0 then (moment n (Ref.T s) 0) ^ (1/(n:ℝ))
  else a * F n s a ^ (-(1/(n:ℝ)))

def loss (n : ℕ) (s a : ℝ) :=
  if a = 0 then Center.mu n s
  else Center.mu n s - (∫ t in Iic a, BP.time s t ∂U_law n s) / F n s a

theorem weight_one (s : ℝ) : (∫ t in BP.interval s, MT.weight s t) = 1 := by
  simpa only [one_mul,integral_exp_neg_Ioi,neg_zero,Real.exp_zero] using
    MT.weighted (s:=s) (fun _ => 1)

theorem F_zero (n : ℕ) (s : ℝ) : F n s 0 = 0 := by
  have hp : ∀ᵐ x ∂U_law n s, 0 < x := (U_mem n s).mono fun _ hx => hx.1
  have hz : U_law n s (Iic 0) = 0 := by
    simpa only [not_lt,Iic] using ae_iff.mp hp
  simp only [F,Measure.real,hz,ENNReal.toReal_zero]

theorem F_eq (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ insert 0 (BP.interval s)) :
    TF.F (BP.interval s) n (MT.weight s) a = F n s a := by
  rcases ha with rfl|ha
  · rw [TF.F_zero _ _ hn (MT.domain _),F_zero]
  rw [TF.F_clip _ _ _ ha.1,cdf_eq hn hs ha]

theorem b_eq (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ insert 0 (BP.interval s)) :
    TF.b (BP.interval s) n (MT.weight s) a = b n s a := by
  rcases ha with rfl|ha
  · rw [TF.Model.b_zero n (weight_one s),b,if_pos rfl,one_div,J_eq]
  rw [(MT.model hn hs).b_eq ha,F_eq hn hs (mem_insert_of_mem _ ha),b,if_neg ha.1.ne']

theorem b_mem (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ insert 0 (BP.interval s)) :
    b n s a ∈ BP.interval s := (b_eq hn hs ha) ▸ (MT.model hn hs).b_mem ha

theorem D_cut (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ insert 0 (BP.interval s)) :
    TF.D (BP.interval s) n (MT.weight s) (TF.U (BP.interval s) n (MT.weight s) a) =
      1 - F n s (b n s a) := by
  rw [(MT.model hn hs).D_eq ha,b_eq hn hs ha,F_eq hn hs (mem_insert_of_mem _ (b_mem hn hs ha))]

theorem loss_eq (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (ha : a ∈ insert 0 (BP.interval s)) :
    TF.d (BP.interval s) n (MT.weight s) (BP.time s)
      (TF.U (BP.interval s) n (MT.weight s) a) = loss n s a := by
  rcases ha with rfl|ha
  · rw [loss,if_pos rfl,d_zero hn hs]
  rw [loss,if_neg ha.1.ne',d_cut hn hs ha]

theorem quotient_eq (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ha : a ∈ insert 0 (BP.interval s)) :
    TF.quotient (BP.interval s) n (MT.weight s) (BP.time s) a =
      (1 - F n s (b n s a)) / loss n s a := by
  rw [TF.quotient,D_cut hn hs ha,loss_eq hn hs ha]

end Planar.TL
