import BBDDCT
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBD
open Dimension ND Ref
variable {n : ℕ} {s a B V C d : ℝ} {K : Set (Space n)} {z : Space n}
  {f : Space n → ℝ} {G : ℕ → Space n → ℝ} {W : ℕ → Set (Space n)}
  {p : ℕ → Space n} {D : ℕ → ℝ} {P Q : ℝ → ℝ}

def extra (n : ℕ) (s V d : ℝ) :=
  BP.time (-s) d*Real.exp (BP.time (-s) d)*d^(n-1)*V

theorem point (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hk : PR.Solid K) (h₀ : 0∈K) (hv : volume.real K≤V) (z : Space n)
    (hd : d∈BP.interval (-s)) :
    IntegrableOn (pos s f K z d) (Ioi 0) ∧
    IntegrableOn (neg s f K z d) (Ioi 0) ∧
    FP.dist s f/d ≤ M f * (max
      (∫ y in Ioi 0, pos s f K z d y)
      (∫ y in Ioi 0, neg s f K z d y) + extra n s V d) := by
  have ht := MT.time_pos hd
  have hp := hd.1
  have hg := gauge hn hs hf hk h₀ z ht
  rw [BP.T_time hd] at hg
  refine ⟨hg.1.div_const d,hg.2.1.div_const d,?_⟩
  refine (div_le_div_of_nonneg_right hg.2.2 hp.le).trans ?_
  unfold pos neg extra
  rw [mul_div_assoc,add_div,←max_div_div_right hp.le,integral_div,integral_div]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hf.M_eq.1.le
  rw [show d^n=d^(n-1)*d by rw [←pow_succ,Nat.sub_add_cancel hn],
    ←mul_assoc, mul_right_comm _ d (volume.real K),mul_div_cancel_right₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_left hv (by positivity)

theorem small (hd : ∀ j, 0<D j) (hd' : Tendsto D atTop (𝓝 0)) (n : ℕ) (s V : ℝ) :
    (∀ᶠ j in atTop, D j∈BP.interval (-s)) ∧
      Tendsto (fun j => extra n s V (D j)) atTop (𝓝 0) := by
  have hD : Tendsto D atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd',Eventually.of_forall hd⟩
  have ht := ((Planar.V.Flat.delta_zero s).comp hD).mono_right nhdsWithin_le_nhds
  refine ⟨hD.eventually (Planar.V.Flat.small_param s),?_⟩
  simpa only [zero_mul] using ((ht.mul ((Real.continuous_exp.tendsto 0).comp ht)).mul (hd'.pow (n-1))).mul_const V

end Planar.BBD

