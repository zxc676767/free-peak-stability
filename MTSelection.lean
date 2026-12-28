import MTUniform
import Mathlib.Topology.Sequences

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


variable {P : ℕ → ℝ → ℝ} {C : ℝ}

theorem dense_limit (hd : Dom I) (hP : ∀ m, Adm I (P m))
    (hc : 0 < C) (hb : ∀ m t, t ∈ I → P m t ≤ C*(1+t))
    (hq : ∀ q : ℚ, (q:ℝ) ∈ I → CauchySeq (fun m => P m q)) (ht : x ∈ I) :
    ∃ u, Tendsto (fun m => P m x) atTop (𝓝 u) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  have hx := hd.pos _ ht
  have hC : 0 < C*(1+x) := by positivity
  obtain ⟨y,hy,hxy⟩ := hd.lt ht
  obtain ⟨q,hxq,hqy⟩ := exists_rat_btwn
    (lt_min hxy (lt_add_of_pos_right x (show 0 < ε/2*x/(C*(1+x)) by positivity)))
  have hqi := hd.lower hy (hx.trans hxq) (le_trans hqy.le (min_le_left _ _))
  have hdq := (lt_div_iff₀ hC).mp (sub_lt_iff_lt_add'.mpr
    (hqy.trans_le (min_le_right _ _)))
  have err : ∀ m, P m q - P m x < ε/2 := by
    intro m
    apply lt_of_mul_lt_mul_left _ hx.le
    have e := mul_le_mul_of_nonneg_left (hb m x ht) (sub_nonneg.mpr hxq.le)
    nlinarith only [e,hdq,(hP m).ratio hd ht hqi hxq]
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hq q hqi) (ε/2) (by positivity)
  refine ⟨N,fun i hi j hj => ?_⟩
  have e := hN i hi j hj
  rw [Real.dist_eq,abs_lt] at e ⊢
  constructor <;> linarith [(hP i).mono ht hqi hxq.le,(hP j).mono ht hqi hxq.le,err i,err j]

theorem selection (hd : Dom I) (hP : ∀ m, Adm I (P m))
    (hc : 0 < C) (hb : ∀ m t, t ∈ I → P m t ≤ C*(1+t)) :
    ∃ R, Adm I R ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x ∈ I,
      Tendsto (fun m => P (φ m) x) atTop (𝓝 (R x)) := by
  let Q : ℕ → ℚ → ℝ := fun m q => if (q:ℝ) ∈ I then P m q else 0
  have hK : IsCompact {f : ℚ → ℝ | ∀ q : ℚ, f q ∈ Icc 0 (C*(1+|(q:ℝ)|))} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have hin : ∀ m, Q m ∈ {f : ℚ → ℝ | ∀ q : ℚ, f q ∈ Icc 0 (C*(1+|(q:ℝ)|))} := by
    intro m q
    unfold Q
    split_ifs with e
    · rw [abs_of_pos (hd.pos _ e)]
      exact ⟨(hP m).nn _ e,hb m _ e⟩
    exact ⟨le_rfl,by positivity⟩
  obtain ⟨v,_,φ,hφ,hlim⟩ := hK.tendsto_subseq hin
  have hq : ∀ q : ℚ, (q:ℝ) ∈ I → CauchySeq (fun m => P (φ m) q) := by
    intro q h
    simpa only [Function.comp_def,Q,if_pos h] using (tendsto_pi_nhds.mp hlim q).cauchySeq
  have ex : ∀ x, ∃ u, x ∈ I → Tendsto (fun m => P (φ m) x) atTop (𝓝 u) := by
    intro x
    by_cases h : x ∈ I
    · obtain ⟨u,hu⟩ := dense_limit hd (fun m => hP (φ m)) hc (fun m => hb (φ m)) hq h
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose R hR using ex
  refine ⟨R,⟨?_,?_,hd.convex,?_⟩,φ,hφ,hR⟩
  · exact fun t ht => ge_of_tendsto (hR t ht) (.of_forall fun m => (hP (φ m)).nn _ ht)
  · intro a ha b hb' hab
    exact le_of_tendsto_of_tendsto (hR a ha) (hR b hb')
      (.of_forall fun m => (hP (φ m)).mono ha hb' hab)
  · intro a ha b hb' u v hu hv huv
    exact le_of_tendsto_of_tendsto (((hR a ha).const_smul u).add ((hR b hb').const_smul v))
      (hR _ (hd.convex ha hb' hu hv huv))
      (.of_forall fun m => (hP (φ m)).conc.2 ha hb' hu hv huv)

end Planar.MT
