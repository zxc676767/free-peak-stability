import LHScale

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}
variable {ι : Type*} {L : Filter ι} {F : ι → Space 2 → ℝ} {Z : ι → Space 2}
variable {D G : ι → Set (Space 2)}

def refB (s u v : ℝ) (F : ι → Space 2 → ℝ) (Z : ι → Space 2) (i : ι) :=
  H s u v (F i) (Z i) v

theorem control_limit (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hF : Tendsto F L (near 2 s))
    (hA : Tendsto (fun i => mixed (refB s u v F Z i) (G i)) L (𝓝 1))
    (hB : Tendsto (fun i => volume.real (G i)) L (𝓝 1))
    (hX : Tendsto (fun i => mixed (refB s u v F Z i) (D i)) L (𝓝 x))
    (hY : Tendsto (fun i => volume.real (D i)) L (𝓝 y)) (r R C : ℝ) :
    Tendsto (fun i => control r R C (span s u v (F i)) (Real.sqrt (V.errorV s (F i)))
      (refB s u v F Z i) (D i) (G i)) L (𝓝 (r*Real.sqrt (x^2-y))) := by
  have hl := (span_limit hs h).comp hF
  have hp := sub_pos.mpr (LA.w_strict (s:=s) le_rfl h.lo h.hi)
  have hd := ((error_limit 2 s).comp hF).sqrt
  have h₁ := (hl.const_mul r).mul (((hX.pow 2).sub hY).sqrt)
  have h₂ := (((hl.const_mul r).add_const (Real.sqrt (2*C))).mul_const R).mul
    (((hA.pow 2).sub hB).sqrt)
  have h₃ := ((hd.const_mul (14*C)).mul_const R).mul hA
  have hm := ((h₁.add h₂).add h₃).div hl hp.ne'
  rw [one_pow,sub_self,Real.sqrt_zero,mul_zero,add_zero,mul_zero,zero_mul,zero_mul,add_zero,
    mul_right_comm r,mul_div_cancel_right₀ _ hp.ne'] at hm
  exact hm

theorem limit_bound (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hF : Tendsto F L (near 2 s)) (hR : 0≤R)
    (hA : Tendsto (fun i => mixed (refB s u v F Z i) (G i)) L (𝓝 1))
    (hB : Tendsto (fun i => volume.real (G i)) L (𝓝 1))
    (hX : Tendsto (fun i => mixed (refB s u v F Z i) (D i)) L (𝓝 x))
    (hY : Tendsto (fun i => volume.real (D i)) L (𝓝 y))
    (hm : ∀ᶠ i in L, Body (D i) ∧ Body (G i) ∧ Summand (G i) (D i) R)
    (hb : Real.sqrt (x^2-y)<b) :
    ∀ᶠ i in L, score s u v (F i) (Z i) (D i) < b := by
  have hr : Tendsto (fun r : ℝ => r*Real.sqrt (x^2-y)) (𝓝[>] 1) (𝓝 (Real.sqrt (x^2-y))) :=
    by simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) from
      tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (Real.sqrt (x^2-y))
  obtain ⟨r,hr',hr''⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 1, 1<r from self_mem_nhdsWithin).and
    (hr.eventually_lt_const hb)).exists
  obtain ⟨C,_,hc⟩ := normalized hs h hr'
  have hl := control_limit hs h hF hA hB hX hY r R C
  filter_upwards [hm,hF.eventually hc,hl.eventually_lt_const hr''] with i hi hi' hi''
  exact (hi' (Z i) (D i) (G i) R hi.1 hi.2.1 hR hi.2.2).trans_lt hi''

end Planar.LH
