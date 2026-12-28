import OCRoot
import OCMid
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OC
open Dimension NP KG KL.Plane OA
variable {A B C P K : Set (Space 2)} {e : E ≃L[ℝ] Space 2}
  {δ R : ℝ} {w : Space 2} {p : Dual 2}
open ND JS LU LK JGTV
variable {s u v : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → LH.Map₂}
  {Z : ℕ → Space 2}

theorem limit_upper (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) (hm : ∀ i, MeasurePreserving (m i) volume volume)
    (hK : PR.Solid K) (hv : volume.real K=1)
    (hmix : ∀ Q, LH.Body Q → Tendsto
      (fun i => mixed (normalized (F i) v (m i) (Z i)) Q) atTop (𝓝 (mixed K Q)))
    (hP : LH.Body P) (hR : 0≤R) (hp : LH.Summand K P R) {b : ℝ} (hb : LH.length K P<b) :
    ∀ᶠ i in atTop,
      |mixed (normalized (F i) u (m i) (Z i)) P-mixed (normalized (F i) v (m i) (Z i)) P| /
        (Real.sqrt (V.errorV s (F i))*LH.span s u v (F i)) < b := by
  have hi := identify hs h hf Z m hm
  have hk := LH.body hK
  have hx (Q) (hQ : LH.Body Q) :
      Tendsto (fun i => mixed (LH.refB s u v F 0 i) (m i ⁻¹' Q)) atTop (𝓝 (mixed K Q)) :=
    (hmix Q hQ).congr' (hi.mono (fun i hh => (hh Q hQ _ (Or.inr rfl)).symm))
  have hy (Q) (hQ : LH.Body Q) :
      Tendsto (fun i => volume.real (m i ⁻¹' Q)) atTop (𝓝 (volume.real Q)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
      (LH.vol_pull (hm i) hQ.compact).symm)
  have h₁ := hx K hk
  have h₂ := hy K hk
  rw [LH.diag hK,hv] at h₁
  rw [hv] at h₂
  have hu := LH.limit_bound (G:=fun i => m i ⁻¹' K) (D:=fun i => m i ⁻¹' P)
    hs h hf hR h₁ h₂ (hx P hP) (hy P hP)
    (Eventually.of_forall fun i => ⟨hP.pull _,hk.pull _,hp.pull (hm i) hk hP⟩) hb
  filter_upwards [hi,hu] with i hi' hu'
  simp only [LH.score,LH.deviation,Pi.zero_apply,hi' P hP u (Or.inl rfl),
    hi' P hP v (Or.inr rfl)] at hu'
  exact hu'

end Planar.OC
