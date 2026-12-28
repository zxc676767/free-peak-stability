import LNConjugate

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical RealInnerProductSpace
namespace Planar.LN
open Dimension
variable {n : ℕ} {A B : Set (Space n)} {f g : Space n → ℝ} {x y : Space n}

variable {L : ℝ}
def pool (n : ℕ) (L : ℝ) : Set (Space n → ℝ) :=
  {f | Regular L f ∧ |f 0| ≤ L*L}

def pairs (A B : Set (Space n)) (L : ℝ) :=
  (pool n L ×ˢ pool n L) ∩ {p | Valid A B p.1 p.2}

def score (A B : Set (Space n)) (p : (Space n → ℝ) × (Space n → ℝ)) :=
  (∫ x in A, p.1 x) + ∫ y in B, p.2 y

theorem pool_compact (n : ℕ) (L : ℝ) : IsCompact (pool n L) := by
  let R := fun x : Space n => L * dist x 0 + L*L
  have hc : IsCompact (univ.pi fun x => Icc (-R x) (R x)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hc.of_isClosed_subset ?_ ?_
  · have he : pool n L = {f | Regular L f} ∩ {f | |f 0| ≤ L*L} := rfl
    rw [he]
    refine IsClosed.inter ?_ (isClosed_le (continuous_apply _).abs continuous_const)
    unfold Regular
    simp only [setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_apply x).sub (continuous_apply y)).abs continuous_const
  intro f hf x _
  have h : |f x| ≤ R x := by
    have h₀ := abs_add_le (f x-f 0) (f 0)
    rw [sub_add_cancel] at h₀
    exact h₀.trans (add_le_add (hf.1 x 0) hf.2)
  exact abs_le.mp h

theorem pairs_compact (A B : Set (Space n)) (L : ℝ) : IsCompact (pairs A B L) := by
  refine ((pool_compact n L).prod (pool_compact n L)).inter_right ?_
  unfold Valid
  simp only [setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le continuous_const
      (((continuous_apply x).comp continuous_fst).add ((continuous_apply y).comp continuous_snd))

theorem pairs_nonempty (hL : 0<L) (hA : Radius A L) (hB : Radius B L) :
    (pairs A B L).Nonempty := by
  have hc : (fun _ : Space n => L*L) ∈ pool n L :=
    ⟨fun x y => by simp only [sub_self,abs_zero];positivity,
      (abs_of_nonneg (mul_self_nonneg L)).le⟩
  refine ⟨(_, _),⟨hc,hc⟩,?_⟩
  intro x hx y hy
  exact (le_abs_self _).trans ((abs_real_inner_le_norm x y).trans
    ((mul_le_mul (hA x hx) (hB y hy) (norm_nonneg _) hL.le).trans
      (le_add_of_nonneg_right (mul_self_nonneg _))))

theorem net (ha : IsCompact A) (hL : 0<L) (hf : f ∈ pool n L)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ g in 𝓝[pool n L] f, ∀ x ∈ A, |g x-f x| ≤ ε := by
  let η := ε/3/L
  have hp : 0<η := by unfold η;positivity
  obtain ⟨U,hu,hc⟩ := Metric.totallyBounded_iff.mp ha.totallyBounded η hp
  have hh : ∀ᶠ g in 𝓝[pool n L] f, ∀ y ∈ U, dist (g y) (f y) < ε/3 := by
    refine (eventually_all_finite hu).mpr fun y _ => ?_
    exact (continuous_apply y).continuousWithinAt.eventually
      (Metric.ball_mem_nhds (f y) (by positivity))
  filter_upwards [hh,self_mem_nhdsWithin] with g h hg
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hc hx)
  have he' : L*dist x y ≤ ε/3 := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp (mem_ball.mp hxy).le
  have h₀ := (hg.1 x y).trans he'
  have h₁ := (hf.1 x y).trans he'
  have h₂ := h y hy
  rw [Real.dist_eq] at h₂
  rw [abs_le] at h₀ h₁ ⊢
  rw [abs_lt] at h₂
  constructor <;> linarith only [h₀,h₁,h₂]

theorem integrated_cont (ha : IsCompact A) (hA : volume.real A=1) (hL : 0<L) :
    ContinuousOn (fun f : Space n → ℝ => ∫ x in A, f x) (pool n L) := by
  intro f hf
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [net ha hL hf (half_pos he),self_mem_nhdsWithin] with g h hg
  have hi := ((Regular.cont hL hg.1).continuousOn.integrableOn_compact (μ:=volume) ha)
  have hj := ((Regular.cont hL hf.1).continuousOn.integrableOn_compact (μ:=volume) ha)
  rw [Real.dist_eq,← integral_sub hi hj,← Real.norm_eq_abs]
  have h₀ := norm_setIntegral_le_of_norm_le_const
    (μ:=volume) (f:=fun x => g x-f x) (C:=ε/2) ha.measure_lt_top
    (fun x hx => by rw [Real.norm_eq_abs];exact h x hx)
  rw [hA,mul_one] at h₀
  exact h₀.trans_lt (half_lt_self he)

theorem score_cont (ha : IsCompact A) (hb : IsCompact B)
    (hA : volume.real A=1) (hB : volume.real B=1) (hL : 0<L) :
    ContinuousOn (score A B) (pairs A B L) :=
  ((integrated_cont ha hA hL).comp continuous_fst.continuousOn
    (fun _ h => h.1.1)).add ((integrated_cont hb hB hL).comp
    continuous_snd.continuousOn (fun _ h => h.1.2))

end Planar.LN

