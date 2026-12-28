import JSMeanBudget

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem mass_mismatch (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    (fun f => mass s u v f-1) =O[near n s] mismatch s u v ∧
    (fun f => mass s u v f*gloss s u v f-TS.deficit n s f) =O[near n s] mismatch s u v := by
  obtain ⟨A,_,hA⟩ := weighted hn hs h.lo h.hi
  constructor
  · refine isBigO_iff.mpr ⟨A,?_⟩
    filter_upwards [near_cross hn hs h,near_data n s] with f hc hf
    have hm := moment_small hs hc.2.2.first hc.2.2.second (show 0≤1 by decide)
    rw [profile_mass hf.1 hn] at hm
    rw [Real.norm_eq_abs,Real.norm_of_nonneg
      (show 0≤mismatch s u v f from delta_nn _ _ _ _ _)]
    exact hm.trans (hA hc.2.2)
  refine isBigO_iff.mpr ⟨(Center.mu n s+2)*A,?_⟩
  filter_upwards [near_cross hn hs h,near_data n s] with f hc hf
  rw [Real.norm_eq_abs,Real.norm_of_nonneg
      (show 0≤mismatch s u v f from delta_nn _ _ _ _ _),mul_assoc (Center.mu n s+2)]
  have ht := (V.coeff_aux hs).1
  exact (secant_identity hn hs h hf.1 hc.1).2.trans
    (mul_le_mul_of_nonneg_left (hA hc.2.2) (by positivity))

theorem small_product {α : Type*} {l : Filter α} {u v w : α → ℝ} (hu : Tendsto u l (𝓝 0))
    (hv : v =O[l] w) : (fun x => u x*v x) =o[l] w := by
  exact (((isLittleO_one_iff ℝ).mpr hu).mul_isBigO hv).congr_right (fun _ => one_mul _)

theorem loss_mismatch (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    (fun f => gloss s u v f-TS.deficit n s f) =O[near n s] mismatch s u v := by
  obtain ⟨ha,hb⟩ := mass_mismatch hn hs h
  apply (hb.sub (small_product (gloss_limit hn hs h) ha).isBigO).congr_left
  intro f
  ring

end Planar.JS
