import MVProfiles
import MVDerivative

/-! The first variation is linear in signed directions with linear
growth. Its image on the translated cone of profiles is convex. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.MT.Var

abbrev Coord (k : ℕ) := Fin (k+1) → ℝ

def first (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) (η : ℕ → ℝ → ℝ) (k : ℕ)
    (R S : ℝ → ℝ) (i : Fin (k+1)) := delta I n (fun t => η i t*w t) R S

def C (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) (η : ℕ → ℝ → ℝ) (k : ℕ)
    (R : ℝ → ℝ) : Set (Coord k) :=
  {v | ∃ S, Adm I S ∧ first I n w η k R S - first I n w η k R R = v}

variable {I : Set ℝ} {R S P w : ℝ → ℝ} {n k : ℕ} {η : ℕ → ℝ → ℝ}
variable (h : System I n w η k) (hr : Adm I R)

include h hr

theorem first_int (hs : Adm I S) (i : Fin (k+1)) :
    IntegrableOn (fun t => (η i t * w t * S t) * R t ^ (n-1)) I := by
  have hh := weight_test h i
  rw [← Nat.sub_add_cancel h.dim] at hh
  exact (hh.drop h.dom (growth h.dom hs)).power h.dom (growth h.dom hr)

theorem first_sub (hs : Adm I S) :
    first I n w η k R (fun t => S t - R t) =
    first I n w η k R S - first I n w η k R R := by
  funext i
  simp only [first,delta,Pi.sub_apply,mul_sub,sub_mul]
  rw [integral_sub (first_int h hr hs i) (first_int h hr hr i),mul_sub]

theorem first_add (hs : Adm I S) (hp : Adm I P) :
    first I n w η k R (fun t => S t + P t) =
    first I n w η k R S + first I n w η k R P := by
  funext i
  simp only [first,delta,Pi.add_apply,mul_add,add_mul]
  rw [integral_add (first_int h hr hs i) (first_int h hr hp i),mul_add]

omit h hr in
theorem first_mul (a : ℝ) :
    first I n w η k R (fun t => a*S t) = a • first I n w η k R S := by
  funext i
  simp only [first,delta,Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm a]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem first_mix (hs : Adm I S) (hp : Adm I P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a+b=1) :
    first I n w η k R (fun t => a*S t+b*P t) - first I n w η k R R =
      a • (first I n w η k R S-first I n w η k R R) +
      b • (first I n w η k R P-first I n w η k R R) := by
  rw [first_add h hr (adm_mul ha hs) (adm_mul hb hp),first_mul,first_mul,
    smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]

theorem convex_C : Convex ℝ (C I n w η k R) := by
  rintro _ ⟨S,hs,rfl⟩ _ ⟨P,hp,rfl⟩ a b ha hb he
  exact ⟨_,adm_add (adm_mul ha hs) (adm_mul hb hp),first_mix h hr hs hp ha hb he⟩

omit h in
theorem zero_C : 0 ∈ C I n w η k R := ⟨R,hr,sub_self _⟩

end Planar.MT.Var
