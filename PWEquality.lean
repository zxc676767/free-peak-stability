import PWLimit
import OSBudget
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PW
open Dimension ND JS
variable {s c C u v b : ℝ} {B L : ℝ → ℝ}
  {F : ℕ → Space 2 → ℝ} {ε : ℕ → ℝ}


/-- Saturation of the actual supremum is equivalent to saturation of
the coefficient, independently of whether a supremum is attained. -/
theorem relative_iff (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L) (hp : LX.Peak B L c)
    (h : Sequential s (OK.sharp s B L c)) (hε : Tendsto ε atTop (𝓝[>] 0)) :
    Tendsto (fun j => FP.dist s (F j)/FP.modulus 2 s (ε j)) atTop (𝓝 1) ↔
    Tendsto (fun j => FP.dist s (F j)/Real.sqrt (ε j)) atTop (𝓝 (OK.sharp s B L c)) := by
  have ha := OK.positive (s:=s) (by simpa using hs) hp
  have hh := (limit hs hq hp h).comp hε
  have hi : ∀ᶠ j in atTop, 0<ε j := hε.eventually self_mem_nhdsWithin
  constructor
  · intro ht
    have ht' := ht.mul hh
    rw [one_mul] at ht'
    refine ht'.congr' ?_
    filter_upwards [hi,hh.eventually_const_lt ha] with j hj hj'
    exact div_mul_div_cancel₀
      ((div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hj)).mp hj').ne'
  intro ht
  have ht' := ht.div hh ha.ne'
  rw [div_self ha.ne'] at ht'
  refine ht'.congr' ?_
  filter_upwards [hi] with j hj
  exact div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hj).ne' _ _

/-- An exact two-level criterion for all asymptotic optimizers, in terms
of budget use, the reconstruction remainder and a geometric infimum. -/
theorem equality (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L) (hp : LX.Peak B L c)
    (h : Sequential s (OK.sharp s B L c)) (hr : Roots 2 s u v)
    (hf : ∀ j, Law s (F j)) (he : ∀ j, 0<ε j) (ht : Tendsto ε atTop (𝓝 0))
    (hb : ∀ j, V.errorV s (F j) ≤ ε j) :
    let A := fun j => level (F j) u
    let D := fun j => level (F j) v
    Tendsto (fun j => FP.dist s (F j)/FP.modulus 2 s (ε j)) atTop (𝓝 1) ↔
      Tendsto (fun j => V.errorV s (F j)/ε j) atTop (𝓝 1) ∧
      Tendsto (fun j => NC.slack s u v (F j)/ε j) atTop (𝓝 0) ∧
      Tendsto (fun j => NL.objective s u v (A j) (D j) /
        Real.sqrt (NL.energy s u v (A j) (D j))) atTop (𝓝 (OK.sharp s B L c)) := by
  have he' : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall he⟩
  have hh := NC.equality le_rfl hs hr hf he ht hb
  dsimp only at hh
  rw [(matching hs hq hp h hr).2] at hh
  exact (relative_iff hs hq hp h he').trans hh

/-- On the moving trapezoid family the relative criterion is explicit. -/
theorem trapezoid_iff (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L) (hp : LX.Peak B L c)
    (h : Sequential s (OK.sharp s B L c)) {U Γ : ℕ → ℝ} {W : ℕ → Space 2}
    (hf : ∀ᶠ i in atTop, 1≤U i ∧ 0≤Γ i ∧ OK.Placed s (U i) (Γ i) (W i) (F i))
    (hε : Tendsto ε atTop (𝓝[>] 0)) (hb : ∀ᶠ i in atTop, V.errorV s (F i)≤ε i) :
    Tendsto (fun j => FP.dist s (F j)/FP.modulus 2 s (ε j)) atTop (𝓝 1) ↔
      Tendsto (fun j => V.errorV s (F j)/ε j) atTop (𝓝 1) ∧
      Tendsto U atTop (𝓝ˢ (Icc (B c/B (-c)) (L (-c)/B c))) ∧
      Tendsto (fun j => W j 0/Real.sqrt (V.errorV s (F j))) atTop (𝓝 0) :=
  (relative_iff hs hq hp h hε).trans (OS.budget_iff (by simpa using hs) hq hp hf hε hb)

end Planar.PW