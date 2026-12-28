import LXTilt
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane
variable {ι : Type*} {L : Filter ι} {K P J Q D A B : Set (Space 2)}
  {s u v p g k R T t a b c d M : ℝ} {F : ι → Space 2 → ℝ}
  {Z : ι → Space 2} {m : ι → Map₂}


def velocity (s u v : ℝ) (F : ι → Space 2 → ℝ) (Z : ι → Space 2)
    (m : ι → Map₂) (i : ι) (Q : Set (Space 2)) : ℝ :=
  (mixed (Dlevel s u v F Z m u i) Q-mixed (Dlevel s u v F Z m v i) Q) /
    (Real.sqrt (V.errorV s (F i))*LH.span s u v (F i))

def oriented (s u v : ℝ) (F : ι → Space 2 → ℝ) (Z : ι → Space 2)
    (m : ι → Map₂) (P : Set (Space 2)) (i : ι) (Q : Set (Space 2)) : ℝ :=
  (if 0 ≤ velocity s u v F Z m i P then (1:ℝ) else -1)*velocity s u v F Z m i Q

theorem data [L.NeBot] (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hF : Tendsto F L (near 2 s)) (hm : ∀ᶠ i in L, MeasurePreserving (m i) volume volume)
    (hk : Body K) (he : Tendsto (fun i => hausdorffDist K (Dlevel s u v F Z m v i)) L (𝓝 0))
    (P : Set (Space 2)) :
    Data L K (oriented s u v F Z m P) ∧
    (fun i => oriented s u v F Z m P i P) =ᶠ[L] Eval s u v F Z m (fun _ => P) := by
  have hl := level_data hs h hF Z hm
  have hd : ∀ᶠ i in L, 0 < Real.sqrt (V.errorV s (F i))*LH.span s u v (F i) := by
    filter_upwards [hF.eventually (near_data 2 s),hF.eventually
      (near_cross (by decide) hs h)] with i hi hq
    exact mul_pos (Real.sqrt_pos.mpr hi.2)
      (sub_pos.mpr (LA.w_strict hq.2.1 h.lo h.hi))
  have hd' (Q : Set (Space 2)) :
      ∀ᶠ i in L, |velocity s u v F Z m i Q| = Eval s u v F Z m (fun _ => Q) i := by
    filter_upwards [hd] with i hi
    rw [velocity,abs_div,abs_of_pos hi]
    rfl
  refine ⟨⟨hk,limit_volume hs h hF hm hk he,?_,?_,?_⟩,?_⟩
  · intro Q D hq hd
    filter_upwards [hl,hm] with i hi hm'
    have hu : Body (Dlevel s u v F Z m u i) := body (solid_image hm' (hi.1 u h.lo))
    have hv := body hi.2.1
    unfold oriented
    rw [← mul_add]
    apply congrArg
    unfold velocity
    rw [m_add hu hq hd,m_add hv hq hd]
    ring
  · intro Q hq t ht
    filter_upwards [hl,hm] with i hi hm'
    have hu : Body (Dlevel s u v F Z m u i) := body (solid_image hm' (hi.1 u h.lo))
    have hv := body hi.2.1
    unfold oriented
    rw [mul_left_comm t]
    apply congrArg
    unfold velocity
    rw [m_scale hu hq ht,m_scale hv hq ht]
    ring

  · intro Q hq R hR ht b hb
    have hc (U : Set (Space 2)) : Tendsto (fun _ : ι => hausdorffDist U U) L (𝓝 0) := by simp
    have hf := LH.upper (G:=fun _ => K) (D:=fun _ => Q) hs h hF hm hk hq he
      (hc Q) (hc K) hR (Eventually.of_forall fun _ => ⟨hq,hk,ht⟩) hb
    filter_upwards [hf,hd' Q] with i hi he'
    rw [oriented,abs_mul,he']
    split <;> simpa using hi
  filter_upwards [hd' P] with i hi
  rw [← hi,oriented]
  split
  · rename_i h₀
    rw [one_mul,abs_of_nonneg h₀]
  · rename_i h₀
    rw [neg_one_mul,abs_of_neg (lt_of_not_ge h₀)]

end Planar.LX
