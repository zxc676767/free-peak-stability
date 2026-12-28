import BPBase
import BLDistance
import BLExtremal
import HDMatched

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

/-- One pair of sequences witnesses both asymptotics on actual sampling spaces.
Every positive dimension uses the same prescribed peak. -/
theorem separation_laws {θ : ℝ} (ht : θ ∈ Ioo (0:ℝ) 1) (hk : 0 < k) :
    ∃ l u : (n : ℕ) → Space n → ℝ,
      (∀ n : ℕ, 0 < n →
        (Law 0 (l n) ∧ M (l n) = k ∧ mean (l n) = θ*n) ∧
        (Law 0 (u n) ∧ M (u n) = k ∧ mean (u n) = θ*n) ∧
        Region n 0 k (θ*n) = Icc (variance (l n)) (variance (u n))) ∧
      Tendsto (fun n => variance (l n)) atTop (𝓝 ((θ/(1-θ))^2)) ∧
      Tendsto (fun n : ℕ => ((n:ℝ)-variance (u n))/HD.leading θ n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (n:ℝ)-variance (u n)) atTop (𝓝[>] (0:ℝ)) ∧
      Tendsto (fun n => distance (u n)) atTop (𝓝 1) := by
  obtain ⟨a,c,hm,_,_,hl,hu,hp,hz⟩ := HD.matched_limits ht
  have hex (n : ℕ) : ∃ l u : Space n → ℝ, 0 < n →
      ((Law 0 l ∧ M l = k ∧ mean l = θ*n) ∧
       (Law 0 u ∧ M u = k ∧ mean u = θ*n) ∧
       Region n 0 k (θ*n) = Icc (variance l) (variance u)) ∧
      variance l = BP.var n (BP.low 0 (a n)) ∧
      variance u = BP.var n (BP.high 0 (c n)) := by
    by_cases hn : 0 < n
    · obtain ⟨ha,hc,_,_,he,hf⟩ := hm n hn
      obtain ⟨l,u,⟨h₁,h₂,_,h₃,h₄⟩,⟨h₅,h₆,_,h₇,h₈⟩,_,hr⟩ :=
        extremal hn (s:=0) (by simp) hk ha hc he hf
      exact ⟨l,u,fun _ => ⟨⟨⟨h₁,h₂,h₃⟩,⟨h₅,h₆,h₇⟩,hr⟩,h₄,h₈⟩⟩
    exact ⟨0,0,fun h => (hn h).elim⟩
  choose l u he using hex
  have h := (eventually_gt_atTop (0:ℕ)).mono he
  refine ⟨l,u,fun n hn => (he n hn).1,hl.congr' ?_,hu.congr' ?_,?_,
    distance_limit ht.2 (h.mono fun n hh => ⟨hh.1.2.1.1,hh.1.2.1.2.2⟩)⟩
  · exact h.mono fun n hh => hh.2.1.symm
  · filter_upwards [h] with n hh
    rw [hh.2.2]
  · refine (tendsto_nhdsWithin_iff.mpr ⟨hz,hp⟩).congr' ?_
    filter_upwards [h] with n hh
    rw [hh.2.2]

theorem no_uniform_modulus :
    ¬ ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] (0:ℝ)) (𝓝 0) ∧
       ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ, Law 0 f → 0 < (n:ℝ)-variance f →
         distance f ≤ ω ((n:ℝ)-variance f) := by
  obtain ⟨_,u,h,_,_,hv,_⟩ := separation_laws
    (show (1/2:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num) zero_lt_one
  exact no_bound_of_seq (θ:=1/2) (p:=u) (by norm_num)
    ((eventually_gt_atTop 0).mono fun n hn => ⟨(h n hn).2.1.1,(h n hn).2.1.2.2⟩) hv

end Planar.BL
