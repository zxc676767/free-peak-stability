import OPProject
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}


def choice (hk : PR.Solid K) (P : Space n → Dual n) (b x : Space n) :=
  foot hk (P x) b

/-- One common sequence of finite nets yields a jointly measurable
family of approximating projections. -/
theorem approximants (hk : PR.Solid K) :
    ∃ Z : ℕ → Param n → Space n,
      (∀ j, Measurable (Z j)) ∧ (∀ j, (range (Z j)).Finite) ∧
      (∀ p b x, Tendsto (fun j => Z j (p,b,x)) atTop (𝓝 (foot hk p b))) ∧
      (∀ j, ∃ t>0, ∀ p b x a,
        reward p b x t (Z j a) ≤ reward p b x t (Z j (p,b,x))) := by
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have hp (j) : 0 < ε j := by unfold ε;positivity
  choose Z hm hf hz h₁ h₂ using fun j => opt_net hk (hp j)
  refine ⟨Z,hm,hf,?_,fun j => ⟨ε j,hp j,h₁ j⟩⟩
  intro p b x
  choose U hu he using fun j => h₂ j _ (foot_spec hk p b).1.1
  exact net_converges hk hp tendsto_one_div_add_atTop_nhds_zero_nat
    (fun j => hz j _) hu (fun j => he j p b x)

theorem foot_meas (hk : PR.Solid K) :
    Measurable (fun a : Dual n × Space n => foot hk a.1 a.2) := by
  obtain ⟨Z,hm,_,ht,_⟩ := approximants hk
  exact measurable_of_tendsto_metrizable
    (f:=fun j a => Z j (a.1,a.2,0)) (fun j => (hm j).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
    (tendsto_pi_nhds.mpr fun a => ht _ _ _)

theorem choice_meas (hk : PR.Solid K) (hP : Measurable P) (b : Space n) :
    Measurable (choice hk P b) :=
  (foot_meas hk).comp (hP.prodMk measurable_const)

theorem reward_injective (ht : 0≤t) (ht' : t<1)
    (h : ∀ x∈S, ∀ y∈S, 0≤(P x-P y) (x-y)) (hr : 0<r)
    (he : ∀ x y, reward (P x) b x r (Y y) ≤ reward (P x) b x r (Y x)) :
    InjOn (flow Y t) S := by
  intro x hx y hy e
  by_contra hn
  let J := tilt P 0 r
  have hm : 0≤ (J x-J y) (Y x-Y y) := by
    have hf := he x y
    have hg := he y x
    simp only [J,tilt,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,innerSL_apply,map_sub,map_zero,
      ContinuousLinearMap.zero_apply,mul_zero,add_zero,inner_sub_right,reward] at hf hg ⊢
    linarith only [hf,hg]
  have hp := add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr ht') (strict_tilt h hr 0 hx hy hn))
    (mul_nonneg ht hm)
  have hv : (1-t) • (x-y)+t • (Y x-Y y)=0 := by
    rw [flow_eq,flow_eq] at e
    rw [smul_sub,smul_sub]
    calc
      _ = ((1-t) • x + t • Y x) - ((1-t) • y + t • Y y) := by abel
      _ = 0 := sub_eq_zero.mpr e
  have hu := congrArg (J x-J y) hv
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_zero] at hu
  exact (ne_of_gt hp) hu

end Planar.OP
