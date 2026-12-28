import JGBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

def ex (k : ℕ) (x : Vec k) := if 0 ≤ x then Real.exp (-(S k x)) else 0

theorem ex_nn (x : Vec k) : 0 ≤ ex k x := by unfold ex; split <;> positivity

theorem ex_meas (k : ℕ) : Measurable (ex k) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id)
    (S_meas _).neg.exp measurable_const

theorem ex_head (x : Vec (k+1)) :
    ex (k+1) x = (Ici 0).indicator (fun t : ℝ => Real.exp (-t)) (hd k x).1 *
      ex k (hd k x).2 := by
  have hm : 0 ≤ x ↔ 0 ≤ x 0 ∧ ∀ i : Fin k, 0 ≤ x i.succ :=
    ⟨fun hm => ⟨hm _,fun _ => hm _⟩,fun h i => Fin.cases h.1 h.2 i⟩
  rw [hd_apply,ex,ex,S,S,Fin.sum_univ_succ,neg_add,Real.exp_add,hm]
  have he : (0 : Vec k) ≤ (fun i => x i.succ) ↔ ∀ i : Fin k, 0 ≤ x i.succ := Iff.rfl
  dsimp only
  rw [he]
  by_cases ha : 0 ≤ x 0 <;> by_cases hb : ∀ i : Fin k, 0 ≤ x i.succ <;>
    simp [ha,hb,indicator]

theorem raw_density (k : ℕ) : raw k = volume.withDensity (fun x => ENNReal.ofReal (ex k x)) := by
  induction k with
  | zero =>
    have he : (fun x => ENNReal.ofReal (ex 0 x)) = (1 : Vec 0 → ℝ≥0∞) := by
      ext x
      simp [ex,S,Subsingleton.elim x (0:Vec 0)]
    rw [he,withDensity_one]
    exact (Measure.pi_of_empty _ (0:Vec 0)).trans (Measure.pi_of_empty _ (0:Vec 0)).symm
  | succ k ih =>
    let g := (Ici (0:ℝ)).indicator (fun t => Real.exp (-t))
    have hg : Measurable g := Measurable.indicator (by fun_prop) measurableSet_Ici
    have hg' (x : ℝ) : 0 ≤ g x := indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x
    have hn : CX.noise = volume.withDensity (fun t => ENNReal.ofReal (g t)) := by
      rw [CX.noise,← withDensity_indicator measurableSet_Ici]
      congr 1
      ext x
      by_cases hx : 0 ≤ x <;> simp [g,hx]
    have h := ((chart_hd k).source.symm _).map_eq
    change (CX.noise.prod (raw k)).map _ = _ at h
    rw [← h,hn,ih,prod_withDensity hg.ennreal_ofReal (ex_meas k).ennreal_ofReal]
    ext A hA
    rw [Measure.map_apply (hd k).symm.measurable hA,withDensity_apply _ ((hd k).symm.measurable hA),
      withDensity_apply _ hA,← lintegral_indicator ((hd k).symm.measurable hA),← lintegral_indicator hA]
    erw [← (chart_hd k).vol.lintegral_comp
      ((hg.ennreal_ofReal.comp measurable_fst |>.mul ((ex_meas k).ennreal_ofReal.comp measurable_snd)).indicator
        ((hd k).symm.measurable hA))]
    apply lintegral_congr
    intro x
    simp only [indicator,mem_preimage,MeasurableEquiv.symm_apply_apply,Function.comp_apply]
    rw [ex_head,ENNReal.ofReal_mul (hg' _)]

end Planar.JG
