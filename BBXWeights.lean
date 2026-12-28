import BBXBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBX
open Dimension BAV YH ICZ
variable {n : ℕ} {s c ε η β l L C h a : ℝ} {x : Space n}

/-- Deviation from the pure unit scaling keeping the moving body centered. -/
def change (n : ℕ) (ε β : ℝ) (x : Space n) (i : Fin n) :=
  x i - β*(mark n ε i)

def dist (n : ℕ) (ε β : ℝ) (x : Space n) :=
  IP.spread (β-1) (change n ε β x)

def margin (n : ℕ) (l L ε : ℝ) :=
  side n ε*l-2*area n ε*width n ε*L

theorem dist_nn (n : ℕ) (ε β : ℝ) (x : Space n) : 0≤dist n ε β x :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem dist_eq : dist n ε β x=0 ↔ β=1 ∧ x=mark n ε := by
  rw [dist,IP.locked]
  constructor
  · rintro ⟨hb,hx⟩
    have hb' := sub_eq_zero.mp hb
    refine ⟨hb',?_⟩
    ext i
    have he := congrFun hx i
    simp only [change,hb',one_mul,Pi.zero_apply] at he
    exact sub_eq_zero.mp he
  · rintro ⟨rfl,rfl⟩
    exact ⟨sub_self _,funext fun i => by simp [change]⟩

theorem change_sum :
    ∑ i, change n ε β x i = total n x-β*total n (mark n ε) := by
  simp only [total_apply,change,Finset.sum_sub_distrib,Finset.mul_sum]

theorem area_pos (n : ℕ) (hε : 0<ε) : 0<area n ε := by
  unfold area
  positivity

theorem small (hn : 1<n) (hl : 0<l) (L : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ε∈Ioo (0:ℝ) 1 ∧ 0<side n ε ∧ 0<margin n l L ε := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (area n) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (show n-1≠0 by omega),zero_div] using
      (hi.pow (n-1)).div_const ((n-1).factorial:ℝ)
  have h₂ : Tendsto (side n) (𝓝[>] 0) (𝓝 (2^(n-1))) := by
    simpa only [sub_zero] using h₁.const_sub (2^(n-1))
  have h₃ : Tendsto (margin n l L) (𝓝[>] 0) (𝓝 (2^(n-1)*l)) := by
    simpa only [mul_zero,zero_mul,sub_zero] using (h₂.mul_const l).sub
      (((h₁.const_mul 2).mul (hi.const_sub (n:ℝ))).mul_const L)
  filter_upwards [eventually_mem_nhdsWithin,hi.eventually_lt_const zero_lt_one,
    h₂.eventually_const_lt (by positivity : (0:ℝ)<2^(n-1)),
    h₃.eventually_const_lt (by positivity : (0:ℝ)<2^(n-1)*l)] with ε he he' hs hm
  exact ⟨⟨he,he'⟩,hs,hm⟩
end Planar.BBX
