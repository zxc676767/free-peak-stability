import OAEstimate
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension KL.Plane
variable {A B C P J : Set (Space 2)} {t : ℝ}
open KG
variable {e : E ≃L[ℝ] Space 2} {p q : E} {δ D W R : ℝ}

theorem reads_ball (he : MeasurePreserving e volume volume) (hp : ‖p‖≤1) :
    ∃ P, Reads e P p := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hp
  exact exists_test he p ((le_abs_self _).trans (max_le_iff.mp hp).1)
    ((le_abs_self _).trans (max_le_iff.mp hp).2)

def residual (e : E ≃L[ℝ] Space 2) (A B : Set (Space 2)) (δ : ℝ) (p : E) :=
  (readout (e ⁻¹' A) p-readout (e ⁻¹' B) p)/(2*δ)

theorem holder (he : MeasurePreserving e volume volume) (hJ : Reads e J 0)
    (hA : PR.Solid A) (hB : PR.Solid B) (ha : volume.real A=1) (hb : volume.real B=1)
    (hu : mixed A B ≤ 3) (hδ : 0<δ) (hd : mixed A B-1 ≤ 2*D*δ^2)
    (hw : spanSize (e ⁻¹' B) ≤ W) (hp : ‖p‖≤1) (hq : ‖q‖≤1) :
    (residual e A B δ p - residual e A B δ q)^2 ≤
      16*D*(W^2+2*spanSize (e ⁻¹' J))*‖p-q‖ := by
  obtain ⟨P,hP⟩ := reads_ball he hp
  obtain ⟨T,hT⟩ := reads_ball he hq
  have hl : 1 ≤ mixed A B := by
    simpa [ha,hb] using LH.mixed_lower (LH.body hA) (LH.body hB)
  have hr : -(4*spanSize (e ⁻¹' J)*‖p-q‖) ≤ stepVal e P p q-stepVal e T p q := by
    unfold stepVal
    have h₁ := mul_le_mul_of_nonneg_left (size hP hJ hp) (norm_nonneg (p-q))
    have h₂ := mul_le_mul_of_nonneg_left (size hT hJ hq) (norm_nonneg (p-q))
    linarith only [h₁,h₂,(abs_le.mp (mod_bound (hP.1.pre e) p q)).1,
      (abs_le.mp (mod_bound (hT.1.pre e) p q)).2]
  have hs : ‖p-q‖ ≤ 2 := by linarith only [hp,hq,norm_sub_le p q]
  have hn := numeric hl hu hd (norm_nonneg _) hs (span_nn (hJ.1.pre e))
    ((mod_bound ((LH.body hB).pre e) p q).trans
      (mul_le_mul_of_nonneg_left hw (norm_nonneg _))) hr (sharp hA hB ha hb hP hT)
  unfold residual
  rw [← sub_div,div_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  unfold stepVal at hn
  linarith only [hn]

theorem scale (h : KL.Body (e ⁻¹' A)) (ht : 0<t) (p : E) :
    readout (e ⁻¹' A) (t • p)=t*readout (e ⁻¹' A) p := by
  have hm := top_mul (p:=t • p) h (fun x => p.1*x.1+p.2*x.2) ht
    (by intro x; simp; ring)
  change topVal _ p*t = _ at hm
  simp [readout,← hm]
  ring

end Planar.OA
