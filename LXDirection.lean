import LXTilt
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane
variable {ι : Type*} {L : Filter ι} {K P J Q D A B : Set (Space 2)}
  {s u v p g k R T t a b c d M : ℝ} {F : ι → Space 2 → ℝ}
  {Z : ι → Space 2} {m : ι → Map₂}

variable {h : ι → Set (Space 2) → ℝ}

theorem Data.zero (hd : Data L K h) : Tendsto (fun i => h i K) L (𝓝 0) := by
  have hk : Summand K K 2 := ⟨K,hd.compact,fun _ _ => (two_mul _).symm⟩
  have he : length K K = 0 := by simp [length,diagonal hd.compact,hd.unit]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  simp only [dist_zero_right,Real.norm_eq_abs]
  exact hd.bound K hd.compact 2 (by norm_num) hk _ (he.trans_lt hε)

theorem opposite (hk : Body K) (hv : volume.real K=1)
    (hp : Body P) (hq : Body Q) (hd : Body D) (ht : 0≤T) (he : Q+D=T • K) :
    cross K P D = -cross K P Q := by
  have h1 := m_add hk hq hd
  have h2 := m_add hp hq hd
  rw [he,m_scale hk hk ht,diagonal hk,hv] at h1
  rw [he,m_scale hp hk ht,LH.symm P K] at h2
  unfold cross
  linarith only [h2,congrArg (fun x => mixed K P*x) h1]

theorem Data.direction (hd : Data L K h) (hp : Part K P)
    (hm : 0<M) (he : length K P=M) (hl : Tendsto (fun i => h i P) L (𝓝 M))
    (hq : Part K Q) : Tendsto (fun i => h i Q) L (𝓝 (cross K P Q/M)) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun _ hb => hd.upper hp hq hm he hl hb⟩
  intro a ha
  obtain ⟨b,hb,hc⟩ := exists_between ha
  obtain ⟨hQ,D,T,hD,hT,hq'⟩ := hq

  have hD' : Part K D := ⟨hD,Q,T,hQ,hT,(add_comm _ _).trans hq'⟩
  have hu : cross K P D/M < -b := by
    rw [opposite hd.compact hd.unit hp.1 hQ hD hT hq',neg_div]
    exact neg_lt_neg hc
  have hv := hd.zero.const_mul T
  rw [mul_zero] at hv
  filter_upwards [hd.sum Q D hQ hD,hd.scale K hd.compact T hT,
    hd.upper hp hD' hm he hl hu,hv.eventually_const_lt (sub_neg.mpr hb)] with i hi hk hi' hk'
  rw [hq',hk] at hi
  change a-b<T*h i K at hk'
  linarith only [hi,hi',hk']

end Planar.LX
