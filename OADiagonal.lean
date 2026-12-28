import OAHead
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension KG LP
variable {A B : Set E} {a b : ℝ}

open TopologicalSpace
def Regular (M : ℝ) (f : E → ℝ) : Prop :=
  f 0=0 ∧ ∀ R : ℝ, 0<R → ∀ x y : E, ‖x‖≤R → ‖y‖≤R →
    (f x-f y)^2 ≤ M*R*‖x-y‖

variable {M : ℝ} {f : ℕ → E → ℝ}

theorem uniform_at (hm : 0<M) (hf : ∀ j, Regular M (f j)) (x : E)
    {ε : ℝ} (he : 0<ε) :
    ∃ d : ℝ, 0<d ∧ ∀ y, dist x y<d → ∀ j, dist (f j x) (f j y)<ε := by
  let R := ‖x‖+1
  have hr : 0<R := by unfold R; positivity
  refine ⟨min 1 (ε^2/(M*R)),by positivity,?_⟩
  intro y hd j
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd
  have hy : ‖y‖ ≤ R := by
    rw [dist_comm,dist_eq_norm] at h₁
    unfold R
    linarith only [h₁, norm_sub_norm_le y x]
  have h := (hf j).2 R hr x y (by unfold R; simp) hy
  rw [dist_eq_norm] at h₂
  have h' := h.trans_lt ((lt_div_iff₀' (by positivity : 0<M*R)).mp h₂)
  rw [Real.dist_eq]
  nlinarith only [h',he,sq_abs (f j x-f j y), abs_nonneg (f j x-f j y)]

theorem diagonal (hm : 0<M) (hf : ∀ j, Regular M (f j)) :
    ∃ (φ : ℕ → ℕ) (u : E → ℝ), StrictMono φ ∧
      ∀ y, Tendsto (fun j => f (φ j) y) atTop (𝓝 (u y)) := by
  let x := denseSeq E
  let c (k : ℕ) := Real.sqrt (M*(‖x k‖+1)*‖x k‖)
  let V := {z : ℕ → ℝ | ∀ k, z k ∈ Icc (-c k) (c k)}
  have hc : IsCompact V := isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨z,_,φ,hφ,hz⟩ := hc.tendsto_subseq (x:=fun j k => f j (x k)) (by
    intro j k
    have h := (hf j).2 (‖x k‖+1) (by positivity) (x k) 0 (by simp)
      (by rw [norm_zero]; positivity)
    rw [(hf j).1,sub_zero,sub_zero] at h
    exact abs_le.mp (Real.abs_le_sqrt h))
  have hlim (y : E) : ∃ l, Tendsto (fun j => f (φ j) y) atTop (𝓝 l) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨d,hd,hu⟩ := uniform_at hm hf y (by positivity : 0<ε/3)
    obtain ⟨k,hk⟩ := (denseRange_denseSeq E).exists_dist_lt y hd
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp
      (tendsto_pi_nhds.mp hz k).cauchySeq (ε/3) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    have ht : dist (f (φ m) (x k)) (f (φ n) (x k))<ε/3 := hN m hm n hn
    have hb := hu (x k) hk (φ n)
    rw [dist_comm] at hb
    change dist (f (φ m) y) (f (φ n) y) < ε
    exact (dist_triangle _ (f (φ m) (x k)) _).trans_lt (by
      linarith only [hu (x k) hk (φ m),ht,hb,
        dist_triangle (f (φ m) (x k)) (f (φ n) (x k)) (f (φ n) y)])
  choose u hu using hlim
  exact ⟨φ,u,hφ,hu⟩

end Planar.OA
