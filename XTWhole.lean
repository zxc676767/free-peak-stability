import XTRigidity

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.XT
open Ref
variable {n : ℕ} {s t m B y z : ℝ} {e : ℕ → ℝ → ℝ}

def profile (n : ℕ) (s B : ℝ) := (Ioi (0:ℝ)).indicator (optimum n s B)

theorem profile_int (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (B : ℝ) :
    Integrable (profile n s B) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (opt_int hn hs B)

theorem whole_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (B : ℝ) {f : ℝ → ℝ}
    (hi : Integrable f) (hp : ∀ᵐ y ∂volume, 0≤f y) :
    (∫ y, |f y-profile n s B y|) = (∫ y in Ioi 0, |f y-optimum n s B y|) +
      ((∫ y, f y)-(∫ y in Ioi 0, f y)) := by
  have h : Integrable (fun y => |f y-profile n s B y|) :=
    (hi.sub (profile_int hn hs B)).abs
  rw [←integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi h,
    ←integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hi,add_sub_cancel_left]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [profile,indicator_of_mem hy]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi.compl,ae_restrict_of_ae hp] with y hy hy'
  rw [profile,indicator_of_not_mem (show y∉Ioi (0:ℝ) from hy),sub_zero,abs_of_nonneg hy']

/-- For losses on the whole real line the bound is saturated precisely when
    the positive-height profile is attained in L¹ and all other mass vanishes. -/
theorem whole_rigidity (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hi : ∀ᶠ j in atTop, Integrable (e j))
    (hp : ∀ᶠ j in atTop, ∀ᵐ y ∂volume, 0≤e j y)
    (h : ∀ y z : ℝ, 0<y → y<z → ∀ r : ℝ, r<B*((T s y)⁻¹-(T s z)⁻¹) →
      ∀ᶠ j in atTop, r≤e j y/(Real.exp (-y)*T s y^n)+e j z/(Real.exp (-z)*T s z^n)) (hB : 0≤B) :
    Tendsto (fun j => ∫ y, e j y) atTop (𝓝 (B*spread n s)) ↔
    Tendsto (fun j => ∫ y, |e j y-profile n s B y|) atTop (𝓝 0) := by
  constructor
  · intro he
    have hi' : ∀ᶠ j in atTop, IntegrableOn (e j) (Ioi 0) := hi.mono fun _ hj => hj.integrableOn
    have hp' : ∀ᶠ j in atTop, ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤e j y :=
      hp.mono fun _ hj => ae_restrict_of_ae hj
    have ht : Tendsto (fun j => ∫ y in Ioi 0, e j y) atTop (𝓝 (B*spread n s)) := by
      refine tendsto_order.mpr ⟨?_,?_⟩
      · intro r hr
        obtain ⟨r',hr',h'⟩ := exists_between hr
        filter_upwards [sharp hn hs hi' hp' h r' h'] with j hj
        exact hr'.trans_le hj
      intro r hr
      filter_upwards [he.eventually_lt_const hr,hi,hp] with j hj hi₀ hp₀
      exact (setIntegral_le_integral hi₀ hp₀).trans_lt hj
    have hl := ((rigidity hn hs hi' hp' h hB).mp ht).add (he.sub ht)
    rw [sub_self,add_zero] at hl
    refine hl.congr' ?_
    filter_upwards [hi,hp] with j hj hj'
    exact (whole_eq hn hs B hj hj').symm
  intro hl
  have ht := mass_of_l1 hi (profile_int hn hs B) hl
  rw [profile,integral_indicator measurableSet_Ioi,opt_mass] at ht
  exact ht

end Planar.XT
