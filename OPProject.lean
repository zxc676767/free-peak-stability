import OPNet
import OPFace
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}


theorem net_converges (hk : PR.Solid K) {Z U : ℕ → Space n} {ε : ℕ → ℝ}
    (hε : ∀ j, 0<ε j) (ht : Tendsto ε atTop (𝓝 0))
    (hz : ∀ j, Z j∈K)
    (hu : ∀ j, dist (foot hk p b) (U j) < (ε j)^2)
    (he : ∀ j, reward p b x (ε j) (U j) ≤ reward p b x (ε j) (Z j)) :
    Tendsto Z atTop (𝓝 (foot hk p b)) := by
  let y := foot hk p b
  have hy : y∈face K p := (foot_spec hk p b).1
  have hl : Tendsto U atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => (dist_comm _ _).le.trans (hu j).le) ?_
    simpa using ht.pow 2
  rw [Metric.tendsto_nhds]
  intro r hr
  by_contra hn
  have hh : ∃ᶠ j in atTop, Z j∈K \ ball (foot hk p b) r :=
    (not_eventually.mp hn).mono fun j hj => ⟨hz j,hj⟩
  obtain ⟨q,hq,φ,hφ,hv⟩ := (hk.compact.diff isOpen_ball).tendsto_subseq' hh
  have ht' := ht.comp hφ.tendsto_atTop
  have hu' := hl.comp hφ.tendsto_atTop
  have hc : Continuous (fun u : ℝ × Space n => reward p b x u.1 u.2) := by
    unfold reward;fun_prop
  have hp : p y ≤ p q := by
    have hg := le_of_tendsto_of_tendsto
      ((hc.tendsto _).comp (ht'.prodMk_nhds hu'))
      ((hc.tendsto _).comp (ht'.prodMk_nhds hv))
      (Eventually.of_forall fun j => he (φ j))
    simpa [reward] using hg
  have hm : p y = supVal K p := hy.2
  have hq' : q ∈ face K p := ⟨hq.1,le_antisymm (sup_mem hk hq.1 p) (hm ▸ hp)⟩
  have hh' (j) : ‖b-Z j‖^2 ≤ ‖b-U j‖^2 +
      ε j * (‖p‖ + ⟪x,Z j⟫ - ⟪x,U j⟫) := by
    have hb := (le_abs_self _).trans ((p.le_opNorm (y-U j)).trans
      (mul_le_mul_of_nonneg_left (show ‖y-U j‖ ≤ (ε j)^2 by
        rw [← dist_eq_norm];exact (hu j).le) (norm_nonneg p)))
    rw [map_sub,hm] at hb
    apply le_of_mul_le_mul_left _ (hε j)
    have hi := he j
    unfold reward at hi
    linarith only [hi,hb,sup_mem hk (hz j) p]
  have hs : ‖b-q‖^2 ≤ ‖b-y‖^2 := by
    have hs' := le_of_tendsto_of_tendsto
      ((hv.const_sub b).norm.pow 2)
      (((hu'.const_sub b).norm.pow 2).add (ht'.mul
        (((tendsto_const_nhds (x:=x)).inner (𝕜:=ℝ) hv |>.const_add ‖p‖).sub
          ((tendsto_const_nhds (x:=x)).inner (𝕜:=ℝ) hu'))))
      (Eventually.of_forall fun j => hh' (φ j))
    simpa using hs'
  have hd := foot_pyth (foot_spec hk p) hq' b
  have he' : q=foot hk p b := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    unfold y at hs
    linarith only [hs,hd,sq_nonneg ‖q-foot hk p b‖]
  exact hq.2 (he'.symm ▸ mem_ball_self hr)

end Planar.OP
