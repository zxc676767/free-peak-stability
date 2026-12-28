import OPChoose
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {Y : Space n → Space n} {S : Set (Space n)} {t : ℝ}
  {P : Space n → Dual n}


def Exposed (K : Set (Space n)) (p b : Dual n) (y : Space n) :=
  y∈K ∧ (∀ u∈K, p u ≤ p y) ∧ ∀ u∈K, p y ≤ p u → b y ≤ b u → u=y

theorem net (hK : IsCompact K) (hn : K.Nonempty) (ht : 0<t)
    (hP : Measurable P) (h : ∀ x∈S, ∀ y∈S, 0≤(P x-P y) (x-y)) (b : Dual n) :
    ∃ Y, Select S (tilt P b t) Y ∧ (∀ x, Y x∈K) ∧
      ∀ x y, y∈K → tilt P b t x y ≤ tilt P b t x (Y x) + t^2 * ‖tilt P b t x‖ := by
  obtain ⟨A,ha,hf,hc⟩ := finite_cover_balls_of_compact hK (sq_pos_of_pos ht)
  have hu : A.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (hc hx)
    exact ⟨y,hy⟩
  obtain ⟨Y,hy,hi,he⟩ := finite_select hP h ht b hf hu
  refine ⟨Y,hy,fun x => ha (hi x),?_⟩
  intro x y hx
  obtain ⟨z,hz,hd⟩ := mem_iUnion₂.mp (hc hx)
  rw [mem_ball,dist_eq_norm] at hd
  have hl := (le_abs_self _).trans (((tilt P b t x).le_opNorm (y-z)).trans
    (mul_le_mul_of_nonneg_left hd.le (norm_nonneg _)))
  rw [map_sub] at hl
  linarith only [hl,he x z hz]

theorem eval_limit {g : ℕ → Dual n} {u : ℕ → Space n}
    (hg : Tendsto g atTop (𝓝 p)) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun j => g j (u j)) atTop (𝓝 (p x)) :=
  ((show Continuous (fun v : Dual n × Space n => v.1 v.2) from
    continuous_fst.clm_apply continuous_snd).tendsto (p,x)).comp (hg.prodMk_nhds hu)

theorem net_limit {u : ℕ → Space n} {ε : ℕ → ℝ} {b : Dual n}
    (hK : IsCompact K) (he : ∀ j, 0<ε j) (ht : Tendsto ε atTop (𝓝 0))
    (hu : ∀ j, u j∈K)
    (hm : ∀ j, tilt P b (ε j) x y ≤ tilt P b (ε j) x (u j)+ (ε j)^2 * ‖tilt P b (ε j) x‖)
    (hy : Exposed K (P x) b y) : Tendsto u atTop (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  by_contra hn
  have hh : ∃ᶠ j in atTop, u j∈K \ ball y r :=
    (not_eventually.mp hn).mono fun j hj => ⟨hu j,hj⟩
  obtain ⟨q,hq,φ,hφ,hv⟩ := (hK.diff isOpen_ball).tendsto_subseq' hh
  have ht' := ht.comp hφ.tendsto_atTop
  have hc : Continuous (fun s => tilt P b s x) := by unfold tilt;fun_prop
  have hd : Tendsto (fun j => tilt P b (ε (φ j)) x) atTop (𝓝 (P x)) := by
    simpa [tilt,Function.comp_def] using (hc.tendsto 0).comp ht'
  have h₁ : P x y ≤ P x q := by
    have h₂ := le_of_tendsto_of_tendsto
      (eval_limit hd (tendsto_const_nhds (x:=y)))
      ((eval_limit hd hv).add ((ht'.pow 2).mul hd.norm))
      (Eventually.of_forall fun j => hm (φ j))
    simpa using h₂
  have h₂ : b y ≤ b q := by
    let F := fun s : ℝ => b + s • innerSL ℝ x
    have hf : Continuous F := by unfold F;fun_prop
    have hf' : Tendsto (fun j => F (ε (φ j))) atTop (𝓝 b) := by
      simpa [F,Function.comp_def] using (hf.tendsto 0).comp ht'
    have hle (j) : F (ε j) y ≤ F (ε j) (u j)+ε j*‖tilt P b (ε j) x‖ := by
      apply le_of_mul_le_mul_left _ (he j)
      have hh' := hm j
      simp only [F,tilt,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        smul_eq_mul] at hh' ⊢
      linarith only [hh',hy.2.1 _ (hu j)]
    have h₃ := le_of_tendsto_of_tendsto
      (eval_limit hf' (tendsto_const_nhds (x:=y)))
      ((eval_limit hf' hv).add (ht'.mul hd.norm)) (Eventually.of_forall fun j => hle (φ j))
    simpa using h₃
  exact hq.2 ((hy.2.2 q hq.1 h₁ h₂).symm ▸ mem_ball_self hr)

end Planar.OP
