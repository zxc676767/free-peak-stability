import TSNear
import TSCuts

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TS
open BP Dimension ND MT
variable {n : ℕ} {s a m x y z C : ℝ} {f : Space n → ℝ}


open TA TG
variable {u : ℕ → ℝ} {φ : ℕ → ℕ}

theorem Reg.upper (h : Reg u) (hc : TG.K / 4 < C) :
    ∀ᶠ n in atTop, scaled n (u n) < C := by
  obtain ⟨c,hc',hc''⟩ := exists_between hc
  have hp : 0 < c := (div_pos TG.K_pos (by norm_num : (0:ℝ)<4)).trans hc'
  by_contra hf
  have hf' : ∃ᶠ n in atTop, ¬ scaled n (u n) < C := not_eventually.mp hf
  have hd := h.shift.abs
  rw [abs_zero] at hd
  have he := hf'.and_eventually (h.good.and (hd.eventually (eventually_lt_nhds one_pos)))
  have hex : ∀ j : ℕ, ∃ n ≥ j, ∃ z ∈ interval (u n),
      std n (u n) z ∈ Icc (-(1/c+1)) (1/c+1) ∧
      c * (cost n (u n) z/tau n (u n)) < head n (u n) z*(1-head n (u n) z) := by
    intro j
    obtain ⟨n,hj,hle,⟨hn,hs⟩,hh⟩ := frequently_atTop.mp he j
    obtain ⟨z,hz,ha,hb⟩ := near hn hs hh hp (hc''.trans_le (le_of_not_gt hle))
    exact ⟨n,hj,z,hz,abs_le.mp ha,hb⟩
  choose φ hφ r hr hb he' using hex
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨x,_,ψ,hψ,hx⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun j => std (φ j) (u (φ j)) (r j)) hb
  obtain ⟨hH,hL⟩ := h.cuts (ht.comp hψ.tendsto_atTop) (r:=r ∘ ψ)
    (.of_forall fun j => hr (ψ j)) hx
  have hle := le_of_tendsto_of_tendsto (hL.const_mul c)
    (hH.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hH))
    (.of_forall fun j => (he' (ψ j)).le)
  exact not_le.mpr hc' (gaussian_max hle)

end Planar.TS
