import MHDirection
import MHPeak
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane LB
variable {K P J : ℕ → Set (Space 2)} {d : ℕ → Set (Space 2) → ℝ}
  {s u v a M : ℝ} {U W : ℝ → ℝ} {c : ℕ → ℝ}
  {f : ℕ → Space 2 → ℝ} {z : ℕ → Space 2}
attribute [local instance] LB.unit_prob

def Estimates (K : ℕ → Set (Space 2)) (d : ℕ → Set (Space 2) → ℝ) :=
  ∀ e>0, ∀ᶠ i in atTop, LocalEstimate (K i) (d i) e

theorem Estimates.tight (h : Estimates K d) (hp : ∀ᶠ i in atTop, SmallPart (K i) (P i))
    (hl : ∀ᶠ i in atTop, length (K i) (P i)≤M)
    (ht : Tendsto (fun i => d i (P i)) atTop (𝓝 M)) :
    Tendsto (fun i => length (K i) (P i)) atTop (𝓝 M) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun b hb => hl.mono fun i hi => hi.trans_lt hb⟩
  intro b hb
  have he : 0<(M-b)/8 := by linarith only [hb]
  filter_upwards [h _ he,hp,ht.eventually_const_lt (show (M+b)/2<M by linarith only [hb])] with i hi hp' hu
  linarith only [hi.four he hp',hu]

theorem Estimates.uniform (h : Estimates K d) (hm : 0<M)
    (hp : ∀ᶠ i in atTop, SmallPart (K i) (P i))
    (hl : ∀ᶠ i in atTop, length (K i) (P i)≤M)
    (ht : Tendsto (fun i => d i (P i)) atTop (𝓝 M)) :
    UniformDirection K P d M := by
  intro ε hε
  obtain ⟨e,t,he,ht',hb⟩ := scalar_choose hm hε
  filter_upwards [h _ he,hp,hl,ht.eventually_const_lt (sub_lt_self M he)] with i hi hp' hl' hu
  intro Q hq
  refine (hi.direction hm he ht' hp' hl' hq).trans_lt (lt_of_le_of_lt ?_ hb)
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add
    (by linarith only [hu] : M-d i (P i) ≤ e) le_rfl) ht'.le)) le_rfl

theorem cross_self {A B : Set (Space 2)} (ha : Body A) (hv : volume.real A=1) (hb : Body B) :
    cross A B B=length A B^2 := by
  rw [length_sq ha hv hb,cross,diagonal hb,pow_two]

theorem Estimates.recover (h : Estimates K d) (hm : 0<M)
    (hp : ∀ᶠ i in atTop, SmallPart (K i) (P i))
    (hl : Tendsto (fun i => length (K i) (P i)^2) atTop (𝓝 (M^2)))
    (ht : UniformDirection K P d M) :
    Tendsto (fun i => d i (P i)) atTop (𝓝 M) := by
  have hz : Tendsto (fun i => d i (P i) - length (K i) (P i)^2/M) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht ε hε,hp,h 1 zero_lt_one] with i hi hp' h'
    rw [dist_zero_right,Real.norm_eq_abs,← cross_self (body h'.solid) h'.unit hp'.body]
    exact hi _ hp'
  have ha := hz.add (hl.div_const M)
  simpa only [zero_add,sub_add_cancel,pow_two,mul_div_cancel_right₀ _ hm.ne'] using ha

end Planar.LX
