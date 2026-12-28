import TLGeometry
import TLLifted

/-! Truncated gauge attainments and full positive-deficit equality.
In dimension one the classification is at the level of lifted densities. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TL
open BP ND Dimension MT TS
variable {n : ℕ} {s a b t y m θ : ℝ} {f : Space n → ℝ}
variable {K : Set (Space n)} {z : Space n}

theorem truncated_attained (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m)
    (ha : a ∈ insert 0 (interval s)) (he : TS.ratio n s a = best n s)
    (h : PR.Solid K) (h0 : 0 ∈ K)
    (hv : m * volume.real K * moment n (shape s a) 0 = 1) (z : Space n) :
    let g := truncated s m a K z
    Law s g ∧ M g = m ∧ 0 < deficit n s g ∧
      TD.dist s g = best n s * deficit n s g := by
  obtain ⟨hf,hp,hq⟩ := truncated_law hn hs hm h h0 ha hv z
  have hr := (shape_iff hf hn ha).mp hq
  refine ⟨hf,hp,?_⟩
  rw [deficit,← TL.D_eq hf hn hs,← TL.d_eq hf hn hs,TL.D_congr hr,TL.d_congr hr]
  exact ⟨(MT.model hn hs).d_pos ha,(TS.clip_eq hn hs ha).mpr he⟩

theorem ball_attained (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m)
    (ha : a ∈ insert 0 (interval s)) (he : TS.ratio n s a = best n s) :
    ∃ r : ℝ, 0 < r ∧
      let g := truncated s m a (Metric.closedBall (0 : Space n) r) 0
      Law s g ∧ M g = m ∧ 0 < deficit n s g ∧
        TD.dist s g = best n s * deficit n s g := by
  obtain ⟨r,hr,h,hv⟩ := normalized_ball hn hs hm ha
  exact ⟨r,hr,truncated_attained hn hs hm ha he h (Metric.mem_closedBall_self hr.le) hv 0⟩

theorem equality_body (hf : Law s f) (hn : 1 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hd : 0 < deficit n s f) :
    TD.dist s f = best n s * deficit n s f ↔
      ∃ a ∈ insert 0 (interval s), TS.ratio n s a = best n s ∧
        ∃ (K : Set (Space n)) (z : Space n),
          PR.Solid K ∧ 0 ∈ K ∧ M f * volume.real K * moment n (shape s a) 0 = 1 ∧
          f = truncated s (M f) a K z := by
  have hn' : 0 < n := zero_lt_one.trans hn
  constructor
  · intro h
    obtain ⟨a,ha,he,θ,_,ht,hm⟩ := (TS.linear_eq hf hn' hs hd).mp h
    obtain rfl := ht.resolve_left hn.ne'
    refine ⟨a,ha,he,(shape_geometry hf hn' hs ha).mp ((shape_iff hf hn' ha).mpr ?_)⟩
    intro t ht
    simpa only [one_mul,sub_self,zero_mul,add_zero] using hm t ht
  rintro ⟨a,ha,he,K,z,h,h0,hv,hf'⟩
  have hh := (truncated_attained hn' hs hf.M_eq.1 ha he h h0 hv z).2.2.2
  rw [← hf'] at hh
  exact hh

theorem equality_lifted_one {g : Space 1 → ℝ} (hg : Law s g) (hs : 0 < 1+s)
    (hd : 0 < deficit 1 s g) :
    TD.dist s g = best 1 s * deficit 1 s g ↔
      ∃ a ∈ insert 0 (interval s), TS.ratio 1 s a = best 1 s ∧
        ∃ θ ∈ Ioc (0:ℝ) 1, LiftedMix s g a θ := by
  have hs' : 0 < 1+((1:ℕ):ℝ)*s := by simpa using hs
  rw [TS.linear_eq hg one_pos hs' hd]
  simp only [true_or,true_and,lift_mix_iff hg one_pos hs']

theorem lifted_attained_one (hs : 0 < 1+s) (hm : 0 < m) (ha : a ∈ insert 0 (interval s))
    (he : TS.ratio 1 s a = best 1 s) (hθ : θ ∈ Ioc (0:ℝ) 1) :
    ∃ f : Space 1 → ℝ, Law s f ∧ M f = m ∧ LiftedMix s f a θ ∧
      0 < deficit 1 s f ∧ TD.dist s f = best 1 s * deficit 1 s f := by
  obtain ⟨f,_,_,hf,hp,_,hr,hq⟩ := mixture_attained hs hm ha he hθ
  exact ⟨f,hf,hp,(lift_mix_iff hf one_pos (by simpa using hs)).mp hr,hq⟩

end Planar.TL
