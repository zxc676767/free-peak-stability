import TSTail
import TSDominate
import TGGaussian
import TZLimit

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TS
open BP Dimension ND MT
variable {n : ℕ} {s a m x y z C : ℝ} {f : Space n → ℝ}


open TA TG
variable {u : ℕ → ℝ} {φ : ℕ → ℕ}

structure Reg (u : ℕ → ℝ) : Prop where
  zero : Tendsto u atTop (𝓝 0)
  grow : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*u n)) atTop atTop

theorem Reg.good (h : Reg u) : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < 1+(n:ℝ)*u n :=
  (eventually_gt_atTop 0).and (admissible h.grow)

theorem Reg.local_limit (h : Reg u) :
    (∀ x, Tendsto (fun n => shape n (u n) x) atTop (𝓝 (TG.G x))) ∧
    ∀ᶠ n in atTop, ∀ x, shape n (u n) x ≤ Real.exp (1-|x|/2) := by
  have h1 := s_tau h.zero h.grow
  have h2 := tau_div h.zero h.grow
  have hp : ∀ᶠ n in atTop, 0 < tau n (u n)/(n:ℝ) := by
    filter_upwards [h.good] with n hn
    exact div_pos (tau_pos hn.1 hn.2) (by exact_mod_cast hn.1)
  have hs : ∀ᶠ n in atTop, 0 < u n*tau n (u n)+tau n (u n)/(n:ℝ) := by
    filter_upwards [h.good] with n hn
    rw [param hn.1 hn.2]
    exact inv_pos.mpr (tau_pos hn.1 hn.2)
  exact ⟨TZ.E_limit h1 h2 hp hs,TZ.E_bound h1 h2 hp hs⟩

theorem Reg.dct (h : Reg u) (hφ : Tendsto φ atTop atTop)
    {V : ℕ → ℝ → ℝ} {v : ℝ → ℝ} (hm : ∀ j, Measurable (V j))
    (hb : ∀ᶠ j in atTop, ∀ x, |V j x| ≤ 1+|x|)
    (hl : ∀ᵐ x, Tendsto (fun j => V j x) atTop (𝓝 (v x))) :
    Tendsto (fun j => ∫ x, V j x * shape (φ j) (u (φ j)) x)
      atTop (𝓝 (∫ x, v x * TG.G x)) := by
  obtain ⟨hg,he⟩ := h.local_limit
  apply tendsto_integral_filter_of_dominated_convergence envelope _ _ envelope_int
  · filter_upwards [hl] with x hx
    exact hx.mul ((hg x).comp hφ)
  · exact .of_forall fun j => ((hm j).mul (TZ.E_meas _ _)).aestronglyMeasurable
  filter_upwards [hb,hφ.eventually he] with j hj hB
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ shape (φ j) (u (φ j)) x from TZ.E_nn _ _ _)]
  exact mul_le_mul (hj x) (hB x) (TZ.E_nn _ _ _) (by positivity)

theorem Reg.height (h : Reg u) :
    Tendsto (fun n => TS.height n (u n)) atTop (𝓝 TG.K⁻¹) := by
  have e : Tendsto (fun n => ∫ x, shape n (u n) x) atTop (𝓝 TG.K) := by
    simpa only [id_eq,one_mul,TG.K] using h.dct tendsto_id
      (V:=fun _ _ => 1) (v:=fun _ => 1) (fun _ => measurable_const)
      (.of_forall fun _ _ => by rw [abs_one];exact le_add_of_nonneg_right (abs_nonneg _))
      (.of_forall fun _ => tendsto_const_nhds)
  apply (e.inv₀ K_pos.ne').congr'
  filter_upwards [h.good] with n hn
  exact (eq_inv_of_mul_eq_one_left (total hn.1 hn.2)).symm

theorem Reg.shift (h : Reg u) :
    Tendsto (fun n => TS.shift n (u n)) atTop (𝓝 0) := by
  have e := h.dct tendsto_id (V:=fun _ x => x) (v:=id) (fun _ => measurable_id)
    (.of_forall fun _ _ => le_add_of_nonneg_left zero_le_one)
    (.of_forall fun _ => tendsto_const_nhds)
  simp only [id_eq,mean_zero] at e
  have he := h.height.mul e
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [h.good] with n hn
  exact (first hn.1 hn.2).symm

end Planar.TS
