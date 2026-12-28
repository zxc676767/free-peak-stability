import BAGDom
import BAGPoint
import BAPPoint
import BAQFubini
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAG
open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR
variable {m : ℕ} {s u v y a b c : ℝ}
variable {K : Set (Space (m+2))} {J U : ℕ → Set (Space (m+2))} {z x p : Space (m+2)}
  {F L : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ} {E : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {O W : ℕ → Space (m+2)}

set_option maxHeartbeats 700000 in
theorem at_height (hs : 0<1+(((m+2):ℕ):ℝ)*s) (h : Roots (m+2) s u v) (hf : Tendsto P atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (E j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (P j) v (E j) (O j)) (-W j) z)
      (fun j => move (normalized (P j) u (E j) (O j)) (W j) z)
      J (BAH.rate s P) F)
    (hu : Good U) (hnear : Near K U)
    (hδ : Diff U J (BAH.rate s P)
      (fun ω => power K ω*(IK.offset (T s u/T s v)*F ω + factor s u v*L ω)))
    (hv : Tendsto (fun j => (volume.real (U j)-1)/BAH.rate s P j) atTop
      (𝓝 (-factor s u v*(((m+2):ℕ):ℝ)*YH.q (m+2) s*b))) (hy : 0<y) :
    Tendsto (fun j => HG.delta (BAP.slice s u v (P j) (E j) (O j) (W j) z y)
      (BAQ.fit s u v (P j) (U j) (factor s u v) x y) / BAH.rate s P j) atTop
        (𝓝 (factor s u v*costAt s K (ICY.raw K F b x) L y)) := by
  have hn : 0<(m+2) := Nat.succ_pos _
  obtain ⟨h₁,h₂⟩ := BAP.pointwise_full (o:=O) (w:=W) (z:=z) (g:=F) (M:=J) hs h hf he hal hy
  have ht := Filter.Eventually.mono hu <| fun _ hj => hj.1
  have h₃ := BAQ.fit_geometry hn hs h hf hv hal.body hal.center hnear ht x hy
  have h₄ := BAQ.fit_strong hn hs h hf hv hal.body hal.center hnear ht x hy
  exact combine (F:=F) (G:=L) (x:=x) (b:=b) (U:=U) (J:=J) hn h hy hal.body hal.center hal.pos h₁ h₃ (YR.normalize hn h₂) hδ h₄

theorem price_int
    {A B : ℕ → Set (Space (m+2))} {d : ℕ → ℝ} (hal : Aligned K A B J d F) (hp : p∈K) :
    Integrable (fun ω => power K ω*(IK.offset (T s u/T s v)*F ω+
      factor s u v*ICY.trial K p s c (ICY.raw K F b x) ω)) (σ (m+2)) := by
  have ha := (QC.rate_int hal.body hal.center hal.square).const_mul (IK.offset (T s u/T s v))
  have hb := (BAQ.trial_int (n:=(m+2)) (Nat.succ_pos _) hal hp s c b x).const_mul (factor s u v)
  refine (ha.add hb).congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply]
  ring

end Planar.BAG
