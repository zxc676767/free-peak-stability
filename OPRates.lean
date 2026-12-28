import OPExterior
import OPShape
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension JS JGTV ND Ref
variable {n m : ℕ} {s u v y a t c E : ℝ}
  {f : Space n → ℝ}

open LU
variable {F : ℕ → Space (m+2) → ℝ} {e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {o w : ℕ → Space (m+2)} {z : Space (m+2)}
  {K : Set (Space (m+2))} {C : ℕ → Set (Space (m+2))}
  {g : NJ.Dir (m+2) → ℝ}

variable {x b d : ℝ}


theorem conversion_pos (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hy : 0<y) (hu : y≠u) (hv : y≠v) :
    0<conversion n s u v y := by
  have hq : q u v y≠0 := mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv)
  have h₁ := target_pos hs
  have h₂ := T_pos s hy
  unfold conversion
  positivity

theorem rate_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (hy : 0<y) :
    Tendsto (weightNow s u v y) (near n s) (𝓝 (conversion n s u v y)) := by
  have hl := (slope_limit hn hs h).mul ((offset_limit hn hs h).const_add (T s y))
  rw [add_zero] at hl
  have hd := ((divided_cont n).tendsto _).comp ((profile_limit hn hs hy).prodMk_nhds hl)
  have hp : 0≤(n:ℝ)*(target n s*T s y)^(n-1) :=
    mul_nonneg (by positivity) (pow_nonneg (mul_pos (target_pos hs) (T_pos s hy)).le _)
  have he := hd.abs.const_mul (Real.exp (-y)*|q u v y|)
  change Tendsto _ _ (𝓝 (_*|divided n (target n s*T s y) (target n s*T s y)|)) at he
  rw [divided_diag,abs_of_nonneg hp] at he
  exact he

theorem middle_rate
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      C (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : OQ.Moving K 0 2 g E)
    (hy : y∈Ioo u v) :
    Lower (fun j => rate s u v (F j) y) (amplitude m s u v*cap s u v y*E) := by
  have hn : 0<m+2 := by omega
  refine Lower.unscale ?_ ((rate_limit hn hs h (h.lo.trans hy.1)).comp hf)
    (conversion_pos hn hs (h.lo.trans hy.1) hy.1.ne' hy.2.ne)
  intro a ha
  rw [←mul_assoc,←full,full_middle h hy] at ha
  filter_upwards [bills_sharp hs h hf he hal hE hy ha] with j hj
  rwa [rate_identity] at hj

end Planar.OP
