import JXTaylorBase
import JXTaylorODE

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


open Asymptotics

theorem taylor_zero (n : ℕ) (p : ℝ) :
    (fun c => remainder n c p) =O[𝓝[>] (0:ℝ)] (fun c => c^(n+2)) := by
  refine mv_bound (G:=G₀ n p) (by simp [remainder,base]) (by simp [G₀,base]) ?_
    ((positive n p).mono fun _ h => derivative_zero h.1 h.2)
  unfold G₀
  exact (differentiableAt_const _).mul ((differentiableAt_const _).sub ((differentiableAt_const _).div
    (((differentiableAt_const _).add differentiableAt_id).mul (Cap.diff_c n p 0)) (by simp [base])))

theorem taylor_one (n : ℕ) (p : ℝ) :
    (fun c => deriv (remainder n c) p) =O[𝓝[>] (0:ℝ)] (fun c => c^(n+2)) := by
  have hG : DifferentiableAt ℝ (G₁ n p) 0 := by
    have h := Cap.diff_c n p 0
    have h' := Cap.diff_dc n p 0
    unfold G₁
    exact (differentiableAt_const _).mul ((differentiableAt_const _).sub
      ((((differentiableAt_const _).mul h).sub ((differentiableAt_const _).mul h')).div
        (((differentiableAt_const _).add differentiableAt_id).mul (h.pow 2)) (by simp [base])))
  have hb : jetOne n p =O[𝓝[>] (0:ℝ)] (fun c => c^(n+2)) := by
    exact mv_bound (by simp [jetOne,base]) (by simp [G₁,base]) hG
      ((positive n p).mono fun _ h => derivative_one h.1 h.2)
  exact hb.congr' (((positive n p).filter_mono nhdsWithin_le_nhds).mono
    fun _ h => (first_jet h.2).symm) (EventuallyEq.rfl)

theorem taylor_two (n : ℕ) (p : ℝ) :
    (fun c => deriv (deriv (remainder n c)) p) =O[𝓝[>] (0:ℝ)] (fun c => c^(n+2)) := by
  have hG : DifferentiableAt ℝ (G₂ n p) 0 := by
    have h := Cap.diff_c n p 0
    have h' := Cap.diff_dc n p 0
    have h'' := Cap.diff_ddc n p 0
    have hD := Cap.det_differentiable n p 0
    have hf : DifferentiableAt ℝ (Cap.forcing n p) 0 :=
      (differentiableAt_const _).mul ((((differentiableAt_const _).mul h'').sub
        ((differentiableAt_const _).mul h')).add ((differentiableAt_const _).mul h))
    unfold G₂
    exact (differentiableAt_const _).sub (((hf.mul h).add ((differentiableAt_const _).mul hD)).div
      (((differentiableAt_const _).add differentiableAt_id).mul (h.pow 3)) (by simp [base]))
  have hb : jetTwo n p =O[𝓝[>] (0:ℝ)] (fun c => c^(n+2)) := by
    exact mv_bound (by simp [jetTwo,Cap.det_zero]) (by
        simp [G₂,omitted,Delta.detAt,Cap.forcing_zero,base]) hG
      ((positive n p).mono fun _ h => derivative_two h.1 h.2)
  exact hb.congr' (((positive n p).filter_mono nhdsWithin_le_nhds).mono
    fun _ h => (second_jet h.2).symm) (EventuallyEq.rfl)

/-- The expansion from §8 with a quantitative order for the error and for
its first two exponent derivatives. No restriction on the fixed real p
is needed locally around c = 0. -/
theorem expansion (n : ℕ) (p : ℝ) :
    (∀ c : ℝ, Real.log (Cap.P n c p) =
      (p+n)*Real.log (1+c) -
      (p*(∏ j ∈ Finset.range n, (p+(j+1:ℝ))) / ((n+1).factorial:ℝ))*c^(n+1) +
      remainder n c p) ∧
    ((fun c => remainder n c p) =O[𝓝[>] (0:ℝ)] (fun c => c^(n+2))) ∧
    ((fun c => deriv (remainder n c) p) =O[𝓝[>] (0:ℝ)] (fun c => c^(n+2))) ∧
    ((fun c => deriv (deriv (remainder n c)) p) =O[𝓝[>] (0:ℝ)] (fun c => c^(n+2))) := by
  refine ⟨?_,taylor_zero n p,taylor_one n p,taylor_two n p⟩
  intro c
  rw [remainder,omitted_eq]
  ring

end Planar.JX
