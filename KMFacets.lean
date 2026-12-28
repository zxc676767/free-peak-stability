import KMMeasure

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

variable {η ρ : ℝ} {z : E} {j : Fin 3}

def scale (B ρ : ℝ) := (B+1)/ρ

def upperLoss (F : Set E) (γ η : ℝ) (z : E) (p : ℝ → E) (L : ℝ) :=
  ∫ t, feeUp (fun t => diff F γ η z p L (1,t)) γ t ∂pos

def lowerLoss (F : Set E) (γ η : ℝ) (z : E) (p : ℝ → E) (L : ℝ) :=
  ∫ q, feeAt (diff F γ η z p L) γ q ∂unit.prod pos

theorem cutaway {i : Face} (S : Strip i p L ρ) (M : Bounded B η z) (hg : 0 < γ) :
    0 < scale B ρ ∧ (∀ x, scale B ρ * γ < x → B*γ ≤ ρ*x) := by
  have hb := (abs_nonneg _).trans M.param
  have hρ := S.pos
  refine ⟨div_pos (by positivity) hρ,fun x hx => ?_⟩
  rw [scale,div_mul_eq_mul_div,div_lt_iff₀ hρ] at hx
  linarith only [hx,hg]

theorem upper (S : Strip (true,j) p L ρ) (M : Bounded B η z) (hg : 0 < γ)
    (hF : IsCompact F) (hp : Regular β) :
    β*rate (true,j) η z ≤ upperLoss F γ η z p L + penalty B (scale B ρ) L γ := by
  obtain ⟨hs,hc⟩ := cutaway S M hg
  have hL := S.pos.le.trans S.side
  have ha := (diff_meas hF S.continuous hg.le z η L).comp
    (show Measurable (fun t : ℝ => ((1:ℝ),t)) by fun_prop)
  have hl := slope_bound F p hL hg (r:=1) zero_le_one
  rw [one_mul] at hl
  refine up_cut (A:=fun t => diff F γ η z p L (1,t)) ha
    (fun _ => diff_bound _ _ _ _ _ hL _) hL hg hs (M.rates _) hp hl ?_
  intro t ht he
  have hx := (exact_window S M hg (right_mem_Ioc.mpr zero_lt_one) ht (by
    rw [one_mul];exact hc _ he)).2
  change volume.real (input γ η z p L 1 t) = L+γ*rate (true,j) η z/(1*t) at hx
  dsimp only [diff,slope]
  rw [hx]
  field_simp
  ring

theorem lower (S : Strip (false,j) p L ρ) (M : Bounded B η z) (hg : 0 < γ)
    (hF : IsCompact F) (hC : Convex ℝ F) (h₀ : 0 ∈ F) (hp : Price β) :
    β*rate (false,j) η z ≤ lowerLoss F γ η z p L + penalty B (scale B ρ) L γ := by
  obtain ⟨hs,hc⟩ := cutaway S M hg
  have hL := S.pos.le.trans S.side
  refine truncated (diff_meas hF S.continuous hg.le z η L)
    (diff_bound F _ _ _ _ hL) hL hg hs (M.rates _) hp (slope_ray hC h₀ p hL hg)
    (fun _ hr => slope_bound F p hL hg hr.1.le) ?_
  intro r hr t ht he
  have hx := (exact_window S M hg hr ht (hc _ he)).2
  change volume.real (input γ η z p L r t) = L+γ*rate (false,j) η z/(r*t) at hx
  dsimp only [diff,slope]
  rw [hx]
  have hr' := hr.1
  field_simp
  ring
end Planar.JW.Patch
