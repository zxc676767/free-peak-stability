import BADFit
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAD
open Dimension ND NP NJ OP OT OQ BL HG
variable {n : ℕ} {A B C K Y : Set (Space n)} {a r b c t l d : ℝ}
  {S H J U : ℕ → Set (Space n)} {δ : ℕ → ℝ} {F : Dir n → ℝ}
  {ω : Dir n} {p : Dual n}
open Ref JS LU
variable {s u v y : ℝ} {f g : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {o w z x : Space n} {D N : ℝ}

def constant (n : ℕ) (s u v D N M : ℝ) :=
  3*weight s u v^n*N+M+4*cost n D

theorem constant_pos {M : ℝ} (h : Roots n s u v) (hD : 0<D) (hN : 0<N) (hM : 0<M) :
    0<constant n s u v D N M := by
  have := weight_pos h
  unfold constant cost
  positivity

/-- Uniform in height. No assumption on the interior of the moving actual section. -/
theorem all_heights {M : ℝ} (hn : 0<n) (h : Roots n s u v) (hf : Law s f)
    (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f) (hc' : offsetF s u v f≤1)
    (he : MeasurePreserving e volume volume) (hy : 0<y)
    (hA : A=move (normalized f v e o) (-w) z) (hB : B=move (normalized f u e o) w z)
    (hp : Pair A B C) (ha : volume.real A=1)
    (hN : HG.delta C A+HG.delta C B≤N*d) (hM : HG.delta C K ≤ M*d)
    (hm : BAQ.Matches s u v f g e o w z K a x) (ht : y≠ -BAQ.shift s u v f K)
    (hS : PR.Solid K) (hr : 0<r) (hK : closedBall 0 r ⊆ K)
    (hD : 0<D) (hd : 0<d) (hu : d≤1) (hd' : d=Real.sqrt (V.errorV s f))
    (hi : |T (-s) (BAQ.shift s u v f K)-offsetF s u v f|≤D*d)
    (hx : |a| *‖x‖ ≤ D*r) (hv : volume.real K ≤ 2) :
    (T s y+offsetF s u v f)^n * HG.delta (BAP.slice s u v f e o w z y)
        (BAQ.chart s u v f g e o w z y) ≤
      (T s y+offsetF s u v f)^n * |volume.real (BAP.slice s u v f e o w z y)-1|+
      constant n s u v D N M*d*(1+T s y)^n := by
  obtain ⟨hy',h₂⟩ := fit_bound hn hy hc hc' hm ht hS hr hK hD hd hu hd' hi hx hv
  have h₁ := input hn h hf hk hc hc' he hy hA hB hp ha rfl hN
  have h₀ := (BAP.slice_solid hf hk hc he o w z hy).compact
  have hl := add_pos_of_pos_of_nonneg (T_pos s hy) hc
  have hf' := (pow_pos hl n).le
  have hq : T s y+offsetF s u v f≤1+T s y := by linarith only [hc']
  have h₃ := mul_le_mul (pow_le_pow_left₀ hl.le hq n) hM (delta_nn _ _)
    (by have := T_pos s hy; positivity)
  unfold constant
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left (delta_triangle h₀ hp.c.compact hy') hf',
    mul_le_mul_of_nonneg_left (delta_triangle hp.c.compact hS.compact hy') hf']

end Planar.BAD
