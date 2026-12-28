import MTSystem

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


open BP Ref Dimension ND
variable {s : ℝ} {q : ℕ → ℝ} {f g : Space n → ℝ}

open CX HR
def convertH (q p x : ℝ) :=
  (if q = 1 then x-1 else Real.log (q*x)/(1-q)) - Real.log p

def entropy (f : Space n → ℝ) (q : ℝ) := gap f q - Real.log (M f)

theorem law_adm (h : Law s f) (hn : 0 < n) : Adm (interval s) (radius s f) :=
  ⟨fun _ ht => ((radius_profile h hn).1 _ ht).le,(radius_profile h hn).2.1,(radius_profile h hn).2.2⟩

theorem law_value (h : Law s f) (hn : 0 < n) (q : ℕ → ℝ) :
    value n s q 0 (radius s f) = 1 := (value_mass _ _ _ _).trans (pR_mass h hn).2

theorem from_lift (h : Law s f) (hn : 0 < n) {G : ℝ → ℝ} (hg : Measurable G) :
    (∫ z, G (Z (information f) z) ∂(sampling f).prod noise) =
      ∫ y in Ioi (0:ℝ), pR n s (radius s f) y * G y := by
  letI := h.sampling_prob
  have hz : Measurable (Z (information f)) := ((info_meas h).comp measurable_fst).add measurable_snd
  have hp : Measurable (pR n s (radius s f)) := by
    rw [funext (pR_eq h hn)]
    exact p_meas _ (info_meas h)
  rw [← integral_map hz.aemeasurable hg.aestronglyMeasurable,pR_density h hn,
    integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with y
  rw [pR_eq h hn,smul_eq_mul,ENNReal.toReal_ofReal (p_nonneg _ _ _)]

theorem law_entropy (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hi : max 0 (-(n:ℝ)*s) < q i) :
    entropy f (q i) = convertH (q i) (M f) (value n s q (i+1) (radius s f)) := by
  letI := h.sampling_prob
  unfold entropy convertH value mom
  rw [weighted (fun t => orderTest s q (i+1) t * radius s f t ^ n)]
  by_cases e : q i = 1
  · rw [if_pos e,e,gap_one h hn hs]
    have hm := from_lift h hn (G:=id) measurable_id
    change (∫ z, Z (information f) z ∂(sampling f).prod noise) = _ at hm
    rw [Z_mean (h.moments hn hs).1] at hm
    simp only [id_eq,pR] at hm
    simp only [orderTest,e,if_true,time_T,BL.mean]
    rw [show (∫ y in Ioi (0:ℝ), y * radius s f (T s y)^n * Real.exp (-y)) =
        (∫ x,information f x ∂sampling f)+1 from by
          rw [hm];apply integral_congr_ae;filter_upwards with y;ring, add_sub_cancel_right]
  rw [if_neg e,gap_Z h hn hs hi e]
  have hm := from_lift h hn (G:=fun y => Real.exp ((1-q i)*y)) (by fun_prop)
  unfold momentZ
  rw [hm]
  simp only [orderTest,if_neg e,time_T,pR]
  congr 5
  funext y
  ring

end Planar.MT
