import OWThird
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OW
open Dimension ND NP NJ OQ OR OP LU JGTV LK LT JS Ref
variable {n : ℕ} {s u v y l p q t α β : ℝ}
  {f : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {A B C : Set (Space n)}

variable {m : ℕ} {X : Set (Space (m+2))} {E : ℝ}
  {F : ℕ → Space (m+2) → ℝ} {g : Dir (m+2) → ℝ}
  {M : ℕ → Set (Space (m+2))} {e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {o w w' : ℕ → Space (m+2)} {z : Space (m+2)}

theorem beta_control (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s)) (hy : 0<y) (hy' : y<u ∨ v<y) :
    Tendsto (fun j => OT.beta s u v y (F j)) atTop (𝓝 1) ∧
    ∃ D>0, ∀ᶠ j in atTop, OT.beta s u v y (F j)≤1 ∧
      1-OT.beta s u v y (F j)≤D*(Real.sqrt (V.errorV s (F j)))^2 := by
  have hn : 0<m+2 := by omega
  have hu := (slope_limit hn hs h).mul ((offset_limit hn hs h).const_add (T s y))
  rw [add_zero] at hu
  have ht : Tendsto (fun j => secant s u v (F j) y) atTop (𝓝 (target (m+2) s*T s y)) :=
    hu.comp hf
  have hp := mul_pos (target_pos hs) (T_pos s hy)
  have hb := ((profile_limit hn hs hy).comp hf).div ht hp.ne'
  rw [div_self hp.ne'] at hb
  obtain ⟨R,hR,hr⟩ := near_radius hn hs h hy y
  obtain ⟨L,hL,hl⟩ := near_floor hn hs h hy
  refine ⟨hb,R/L,by positivity,?_⟩
  filter_upwards [hf.eventually (near_data _ _),hf.eventually (near_cross hn hs h),
    hf.eventually hr,hf.eventually hl] with j hj hc hr' hl'
  have h₁ := hl' y le_rfl
  have h₂ := hL.trans_le h₁
  have h₃ : profile s (F j) y≤secant s u v (F j) y :=
    hy'.elim (hc.2.2.below hy) hc.2.2.above
  refine ⟨(div_le_one h₂).mpr h₃,?_⟩
  rw [OT.beta,one_sub_div h₂.ne',Real.sq_sqrt hj.2.le,div_mul_eq_mul_div]
  have hi := hr' y ⟨le_rfl,le_rfl⟩
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₃)] at hi
  exact (div_le_div_of_nonneg_right hi h₂.le).trans
    (div_le_div_of_nonneg_left (mul_pos hR hj.2).le hL h₁)

end Planar.OW
