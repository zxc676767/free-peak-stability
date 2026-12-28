import FSRealize
import FSLow
import FSPress
import FSRate

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

variable {δ η r : ℝ} {f g : Space 1 → ℝ}
open V.Free

namespace Chart
variable (X : Chart s f)

theorem q_pos : 0 ≤ X.q :=
  add_nonneg (X.L.mix.param X.hs).2.2.1 (X.J.mix.param X.hs).2.2.1

theorem lost_pos : 0 ≤ lost 1 s X.c := V.Flat.small_nonneg (one X.hs) _

theorem tv_gap
    (he : BL.tv f g = armDiff s X.L.R X.L.a X.L.u/2 + armDiff s X.J.R X.J.a X.J.u/2)
    (hr : ∀ l : ℝ, δ ≤ l → penalty s l ≤ (1-r)*energy s l) :
    BL.tv f g + r/2*X.tailCost δ ≤ X.q/2 := by
  rw [he,tailCost,q,Arm.a,Arm.a,Arm.u,Arm.u]
  linarith only [X.L.mix.gap X.hs hr,X.J.mix.gap X.hs hr]

theorem tv_le
    (he : BL.tv f g = armDiff s X.L.R X.L.a X.L.u/2 + armDiff s X.J.R X.J.a X.J.u/2) :
    BL.tv f g ≤ X.q/2 := by
  simpa using X.tv_gap (r:=0) (δ:=0) he (fun l hl => by simpa using penalty_le X.hs hl)

theorem upper_gap (hh : X.h < 1) (hc : 0 ≤ X.c) (hc' : 0<X.c → X.c ∈ BP.interval (-s))
    (hr : ∀ l : ℝ, δ ≤ l → penalty s l ≤ (1-r)*energy s l) :
    FP.dist s f + r/2*X.tailCost δ ≤ X.rate := by
  obtain ⟨g,hg,hp,_,he⟩ := X.fitted hh
  rcases hc.eq_or_lt with h|h
  · rw [← h,V.high_zero] at hp
    have hm := (BL.moments hg one_pos (one X.hs) hp).1
    rw [ref_avg (one X.hs)] at hm
    exact (add_le_add_right (FP.upper (f:=f) hg hm) _).trans
      ((X.tv_gap he hr).trans (le_add_of_nonneg_right X.lost_pos))
  obtain ⟨G,ha,_,_⟩ := cap_extension X.hs hg hp hc hc'
  have ht := (ha.bounds one_pos (one X.hs) (hc' h)).2
  have hu := (FP.upper (f:=f) ha.law ha.mean).trans (FL.triangle X.hf hg ha.law)
  rw [rate]
  linarith only [ht,hu,X.tv_gap he hr]

theorem pressure_bound (hh : X.h < 1) (hc : 0 ≤ X.c) (hc' : 0<X.c → X.c ∈ BP.interval (-s))
    (hd : 0<δ) (hb : 0<b) (hE : FL.factor 1 s * X.rate ≤ 1/2)
    (he : ∀ l:ℝ, 0≤l → l≤δ → ((1-b)/2)*energy s l ≤ early s l δ)
    (ht : 2 * FL.factor 1 s * V.ref 1 s (BP.time (-s) X.c+δ) ≤ b)
    (hp' : ∀ g : Space 1 → ℝ, Law s g → BL.ProfileOf g (BP.high s X.c) →
      FL.pressure g (M g * Real.exp (-δ)) ≤ b) :
    (1-2*b)*X.rate-2*X.tailCost δ ≤ FP.dist s f := by
  obtain ⟨g,hg,hp,hm,htv⟩ := X.fitted hh
  have hl := pressure_lower X.hs X.hf hg hp hm hc hc' hd (add_le_add_right (X.tv_le htv) _) hE
  rw [X.exact_pressure hh hg hp hm hd] at hl
  have hpg := hp' g hg hp
  rw [hm] at hpg
  have hr : 0 ≤ X.rate := add_nonneg (div_nonneg X.q_pos (by norm_num)) X.lost_pos
  have h₁ := mul_le_mul_of_nonneg_right ht hr
  have h₂ := mul_le_mul_of_nonneg_left hpg X.lost_pos
  have ht' : (1-b)/2 < 1/2 := by linarith
  have h₃ := cut_lower X.hs X.L ht' he
  have h₄ := cut_lower X.hs X.J ht' he
  simp only [tailCost,rate,q] at *
  linarith only [hl,h₁,h₂,h₃,h₄]

end Chart

end Planar.FS
