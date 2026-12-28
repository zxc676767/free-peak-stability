import OQRays

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

open NP NJ
variable {z : Space n} {L : ℕ → Set (Space n)}

theorem Near.support_limit (ha : PR.Solid A) (hu : ∀ j, PR.Solid (U j))
    (h : Near A U) {p : ℕ → Dual n} {q : Dual n} (hp : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun j => supVal (U j) (p j)) atTop (𝓝 (supVal A q)) := by
  have hb := hp.norm.mul (show Tendsto _ _ _ from h)
  rw [mul_zero] at hb
  have hl := squeeze_zero (fun j => abs_nonneg _) (fun j => support_near ha (hu j) (p j)) hb
  have hh := ((sup_cont ha.compact).tendsto _).comp hp
  have he := hh.sub ((tendsto_zero_iff_abs_tendsto_zero (fun j => supVal A (p j)-supVal (U j) (p j))).mpr hl)
  rw [sub_zero] at he
  simpa only [Function.comp_def,sub_sub_cancel] using he

theorem Near.support_bound (ha : PR.Solid A) (hu : ∀ j, PR.Solid (U j))
    (h : Near A U) {M : ℝ} (hm : 0<M) :
    ∃ B : ℝ, ∀ᶠ j in atTop, ∀ p : Dual n, ‖p‖≤M → |supVal (U j) p|≤B := by
  obtain ⟨R,hR⟩ := ha.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨M*|R|+M,?_⟩
  filter_upwards [Tendsto.eventually_lt_const zero_lt_one h] with j hj
  intro p hp
  obtain ⟨x,hx,he,_⟩ := sup_bound ha p
  have hl : |supVal A p|≤M*|R| := by
    rw [he]
    exact (p.le_opNorm x).trans (mul_le_mul hp ((hR x hx).trans (le_abs_self _)) (norm_nonneg _) hm.le)
  have he' : |supVal (U j) p-supVal A p|≤M := by
    rw [abs_sub_comm]
    exact (support_near ha (hu j) p).trans ((mul_le_mul hp hj.le hausdorffDist_nonneg hm.le).trans_eq
      (mul_one M))
  have hh := abs_add_le (supVal A p) (supVal (U j) p-supVal A p)
  rw [add_sub_cancel] at hh
  exact hh.trans (add_le_add hl he')

def loss (k : ℕ) (K A B : Set (Space n)) (z : Space n) (a : ℝ)
    (W : Dir n → ℝ) (ω : Dir n) :=
  |(supVal B (nu K z ω)-supVal A (nu K z ω))/a-W ω|^k

def Good (k : ℕ) (W : Dir n → ℝ) :=
  AEMeasurable W (σ n) ∧ ∀ R : ℝ, Integrable (fun ω => (R+|W ω|)^k) (σ n)

theorem loss_limit [Nontrivial (Space n)] (hk : PR.Solid K) (ha : PR.Solid A) (hb : PR.Solid B)
    (hl : ∀ j, PR.Solid (L j)) (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j))
    (hL : Near K L) (hU : Near A U) (hV : Near B V) (hz : z∈interior K)
    {k : ℕ} {W : Dir n → ℝ} (hw : Good k W) (a : ℝ) :
    Tendsto (fun j => ∫ ω, loss k (L j) (U j) (V j) z a W ω ∂σ n) atTop
      (𝓝 (∫ ω, loss k K A B z a W ω ∂σ n)) := by
  obtain ⟨hν,M,hM,_,he⟩ := hL.normals hk hl hz
  obtain ⟨R,hR⟩ := hU.support_bound ha hu hM
  obtain ⟨S,hS⟩ := hV.support_bound hb hv hM
  have hm (j) : AEStronglyMeasurable (loss k (L j) (U j) (V j) z a W) (σ n) := by
    have h₁ := (sup_cont (hv j).compact).measurable.comp_aemeasurable (nu_meas (L j) z)
    have h₂ := (sup_cont (hu j).compact).measurable.comp_aemeasurable (nu_meas (L j) z)
    exact (continuous_abs.measurable.comp_aemeasurable
      (((h₁.sub h₂).div aemeasurable_const).sub hw.1)).aestronglyMeasurable.pow k
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => ((S+R)/|a|+|W ω|)^k)
    (Eventually.of_forall hm) ?_ (hw.2 _) ?_
  · filter_upwards [hR,hS,he] with j hr hs hj
    filter_upwards [hj] with ω hω
    rw [Real.norm_eq_abs,loss,abs_pow,abs_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (abs_sub ..).trans (add_le_add ?_ le_rfl)
    rw [abs_div]
    exact div_le_div_of_nonneg_right ((abs_sub ..).trans
      (add_le_add (hs _ hω) (hr _ hω))) (abs_nonneg _)
  filter_upwards [hν] with ω hω
  exact (((((hV.support_limit hb hv hω).sub (hU.support_limit ha hu hω)).div_const a).sub_const
    (W ω)).abs).pow k

end Planar.OQ
