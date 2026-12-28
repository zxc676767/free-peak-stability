import YKHull
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YK
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β k₀ δ ε M : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F G : Dir n → ℝ} {ω : Dir n} {p : Dual n}

def move (K : Set (Space n)) (β : ℝ) (x : Space n) (ω : Dir n) := β+nu K 0 ω x

theorem move_mem [Nontrivial (Space n)] (hk : PR.Solid K) (hz : 0∈interior K)
    (β : ℝ) (x : Space n) : MemLp (move K β x) 2 (σ n) := by
  have h : Near K (fun _ => K) := by simp [Near]
  obtain ⟨_,T,_,hT,_⟩ := h.normals hk (fun _ => hk) hz
  have hm := ((ContinuousLinearMap.apply ℝ ℝ x).continuous.measurable.comp_aemeasurable
    (nu_meas K 0)).aestronglyMeasurable
  refine (memLp_const β).add ((memLp_const (T*‖x‖)).mono' hm ?_)
  filter_upwards [hT] with ω hω
  exact ((nu K 0 ω).le_opNorm x).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))

theorem sup_shell (ha : PR.Solid A) (hk : 0<k₀) (x : Space n) (p : Dual n) :
    supVal (shell A x k₀) p = p x+k₀*supVal A p := by
  have hb := QB.shell_body ha hk x
  obtain ⟨a,ha₀,he,_⟩ := sup_bound ha p
  obtain ⟨_,⟨b,hb₀,rfl⟩,he',_⟩ := sup_bound hb p
  refine le_antisymm ?_ ?_
  · rw [he',map_add,map_smul,smul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sup_mem ha hb₀ p) hk.le)
  rw [he,←smul_eq_mul,←map_smul,←map_add]
  exact sup_mem hb ⟨a,ha₀,rfl⟩ p

def adjust (A B : Set (Space n)) (β : ℝ) (x : Space n) (ω : Dir n) :=
  β*supVal B (nu A 0 ω)+nu A 0 ω x

theorem adjust_limit [Nontrivial (Space n)]
    (hk : PR.Solid K) (hz : 0∈interior K) (hs : ∀ j, PR.Solid (S j))
    (hh : ∀ j, PR.Solid (H j)) (hS : Near K S) (hH : Near K H)
    (ha : Tendsto k atTop (𝓝 β)) (hb : Tendsto Z atTop (𝓝 x)) :
    Tendsto (fun j => ∫ ω, (adjust (S j) (H j) (k j) (Z j) ω - move K β x ω)^2 ∂σ n)
      atTop (𝓝 0) := by
  obtain ⟨ht,M,hM,hK,hS'⟩ := hS.normals hk hs hz
  obtain ⟨N,hN⟩ := hH.support_bound hk hh hM
  let D := (|β|+1)*N+M*(‖x‖+1)
  let T := (D+(|β|+M*‖x‖))^2
  rw [← integral_zero (Dir n) ℝ (μ:=σ n)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => T) ?_ ?_
    (integrable_const T) ?_
  · filter_upwards with j
    have h₁ := (sup_cont (hh j).compact).measurable.comp_aemeasurable (nu_meas (S j) 0)
    have h₂ := (ContinuousLinearMap.apply ℝ ℝ (Z j)).continuous.measurable.comp_aemeasurable
      (nu_meas (S j) 0)
    have hm : AEMeasurable (adjust (S j) (H j) (k j) (Z j)) (σ n) :=
      (aemeasurable_const.mul h₁).add h₂
    exact (hm.aestronglyMeasurable.sub (move_mem hk hz β x).1).pow 2
  · filter_upwards [hS',hN,ha.abs.eventually_lt_const (lt_add_one _),
      hb.norm.eventually_lt_const (lt_add_one _)] with j hj hj' h₁ h₂
    filter_upwards [hK,hj] with ω hω hω'
    have h₃ : |adjust (S j) (H j) (k j) (Z j) ω| ≤ D := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (((nu (S j) 0 ω).le_opNorm _).trans
        (mul_le_mul hω' h₂.le (norm_nonneg _) hM.le)))
      rw [abs_mul]
      exact mul_le_mul h₁.le (hj' _ hω') (abs_nonneg _) (by positivity)
    have h₄ : |move K β x ω| ≤ |β|+M*‖x‖ := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl (((nu K 0 ω).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hω (norm_nonneg _))))
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add h₃ h₄)) 2
  filter_upwards [ht,sphere_touch hk hz] with ω hω hω'
  have he := hH.support_limit hk hh hω
  rw [hω'.support] at he
  have hu := ((show Continuous (fun q : Dual n × Space n => q.1 q.2) from
    continuous_fst.clm_apply continuous_snd).tendsto _).comp (hω.prodMk_nhds hb)
  have hv := (((ha.mul he).add hu).sub_const (move K β x ω)).pow 2
  rw [mul_one,show β+nu K 0 ω x=move K β x ω from rfl,sub_self,
    zero_pow (by decide : (2:ℕ)≠0)] at hv
  exact hv

end Planar.YK
