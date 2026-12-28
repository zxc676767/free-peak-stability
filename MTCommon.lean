import MTBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}

def H (I : Set ℝ) (g : ℝ → ℝ) (a : ℝ) := ∫ t in I, g t * min t a

theorem Dom.convex (h : Dom I) : Convex ℝ I := by
  intro x hx y hy a b ha hb he
  have h₁ := (convex_Ioi (0:ℝ)) (h.pos x hx) (h.pos y hy) ha hb he
  have h₂ := (convex_Iic (max x y)) (le_max_left x y) (le_max_right x y) ha hb he
  have hm : max x y ∈ I := by rcases le_total x y with h|h; rwa [max_eq_right h]; rwa [max_eq_left h]
  exact h.lower hm h₁ h₂

theorem Dom.lt (h : Dom I) (hx : x ∈ I) : ∃ y ∈ I, x < y := by
  have hp : ∀ᶠ y in 𝓝[>] x, y ∈ I := mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds hx)
  exact (hp.and self_mem_nhdsWithin).exists

theorem Adm.cont (h : Adm I R) (hd : Dom I) : ContinuousOn R I := by
  simpa only [hd.isOpen.interior_eq] using h.conc.continuousOn_interior

theorem Adm.ratio (h : Adm I R) (hd : Dom I) (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) :
    x * R y ≤ y * R x := by
  have hg : Continuous (fun u => (x-u)*R y) := by fun_prop
  have hk : Continuous (fun u => (y-u)*R x) := by fun_prop
  suffices (x-0)*R y ≤ (y-0)*R x by simpa only [sub_zero] using this
  apply le_of_tendsto_of_tendsto
    ((hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
    ((hk.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (isOpen_Iio.mem_nhds (show (0:ℝ) ∈ Iio x from hd.pos _ hx))] with u hu hux
  have hu' := hd.lower hx hu (le_of_lt hux)
  have h₁ := sub_pos.mpr (show u < x from hux)
  have h₂ := sub_pos.mpr hxy
  have h₃ := sub_pos.mpr ((show u < x from hux).trans hxy)
  have he := h.conc.2 hu' hy (div_pos h₂ h₃).le (div_pos h₁ h₃).le
    (by rw [← add_div,div_eq_iff h₃.ne']; ring)
  simp only [smul_eq_mul] at he
  rw [show (y-x)/(y-u)*u + (x-u)/(y-u)*y = x by field_simp; ring] at he
  have hh := le_trans (le_add_of_nonneg_left (mul_nonneg (div_pos h₂ h₃).le (h.nn _ hu'))) he
  rw [div_mul_eq_mul_div,div_le_iff₀' h₃] at hh
  exact hh

theorem Adm.bound (h : Adm I R) (hd : Dom I) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ I, R t ≤ C*(1+t) := by
  obtain ⟨a,ha⟩ := hd.nonempty
  have hp := hd.pos _ ha
  have hn := h.nn _ ha
  have hv := div_nonneg hn hp.le
  refine ⟨1 + R a + R a / a,by positivity,?_⟩
  intro t ht
  have ht' := hd.pos _ ht
  rcases le_or_gt t a with he|he
  · exact (h.mono ht ha he).trans (by nlinarith only [hv,hn,ht',mul_nonneg hv ht'.le,mul_nonneg hn ht'.le])
  have h1 : R t ≤ R a / a * t := by
    rw [div_mul_eq_mul_div,le_div_iff₀' hp,mul_comm (R a)]
    exact h.ratio hd ha ht he
  exact h1.trans (by nlinarith only [hv,hn,ht',mul_nonneg hn ht'.le])

end Planar.MT
