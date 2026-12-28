import FLTrade
import FSRef

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension V.Free FL
variable {s c δ E t R d : ℝ} {f g G h : Space 1 → ℝ}

theorem cap_extension (hs : 0 < 1+s) (hg : Law s g)
    (hp : BL.ProfileOf g (BP.high s c)) (hc : 0 ≤ c) (hc' : 0 < c → c ∈ BP.interval (-s)) :
    ∃ G, Approx s c g G ∧ 0 < 1-lost 1 s c ∧ 0 ≤ BP.time (-s) c := by
  rcases hc.eq_or_lt with h|h
  · subst c
    have he : BP.time (-s) 0 = 0 := by simp [BP.time]
    have hr : lost 1 s 0 = 0 := by simp [lost,he,V.Flat.small]
    have hm := (BL.moments hg one_pos (one hs) hp).1
    rw [V.high_zero,ref_avg (one hs)] at hm
    refine ⟨g,⟨hg,hp,hg,hm,?_,?_⟩,?_,he.ge⟩
    · simp [he,hr]
    · intro x
      simp [hr,min_eq_right (hg.M_eq.2 x)]
    simp [hr]
  obtain ⟨G,ha⟩ := exists_approx hg one_pos (one hs) (hc' h) hp
  have ht := MT.time_pos (hc' h)
  exact ⟨G,ha,(V.Flat.ratio_density (one hs) ht).1,ht.le⟩

theorem clip_pressure (hg : Law s g) (hG : Law s G) (hr : 0 < R)
    (he : ∀ x, R*g x = min (R*M g) (G x)) (ht : 0 ≤ t) (hm : t ≤ M g) :
    pressure G (R*t) = 1-R + R*pressure g t := by
  have h₁ (x) : max (G x - R*t) 0 = (G x - R*g x) + R*max (g x-t) 0 := by
    rcases le_total (R*M g) (G x) with hx|hx
    · have ha : g x = M g := mul_left_cancel₀ hr.ne' ((he x).trans (min_eq_left hx))
      have hb := (mul_le_mul_of_nonneg_left hm hr.le).trans hx
      rw [ha,max_eq_left (sub_nonneg.mpr hm),max_eq_left (sub_nonneg.mpr hb)]
      ring
    have ha : R*g x = G x := (he x).trans (min_eq_right hx)
    rw [← ha,sub_self,zero_add,← mul_sub]
    rcases le_total (g x) t with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,
        max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr h))]
    rw [max_eq_left (sub_nonneg.mpr h),max_eq_left (mul_nonneg hr.le (sub_nonneg.mpr h))]
  unfold pressure
  simp_rw [h₁]
  have hi : Integrable (fun x => G x - R*g x) volume := hG.integrable.sub (hg.integrable.const_mul R)
  rw [integral_add hi
    ((pressure_int hg ht).const_mul R),integral_sub hG.integrable (hg.integrable.const_mul R),
    integral_const_mul,integral_const_mul,hg.mass,hG.mass,mul_one]

end Planar.FS

