import BBUZero
import BBUShell
import BBGResult
import BBDDCT
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBU
open ND BBG Dimension Ref HG BAV NP
variable {n : ℕ} {s c d y r t a b z u v w ε η ρ δ X : ℝ} {K P W A : Set (Space n)}
  {x p : Space n} {f g : Space n → ℝ}

variable {F : ℝ → Space n → ℝ} {D : ℕ → ℝ}

def shape (n : ℕ) (ε η r t d : ℝ) :=
  NJ.center (tent n ε (ε+d*(η-ε)*t) (ε+d*(η-ε)*r)) (mark n ε)

def Safe (ε η r t d : ℝ) :=
  d<1 ∧ ε<ε+d*(η-ε)*t ∧ ε+d*(η-ε)*t<1 ∧ ε<ε+d*(η-ε)*r ∧ ε+d*(η-ε)*r<1

theorem safe (hε : ε<1) (he : ε<η) (hr : 0<r) (ht : 0<t)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0)) :
    ∀ᶠ j in atTop, Safe ε η r t (D j) := by
  have h (a : ℝ) : Tendsto (fun j => ε+D j*(η-ε)*a) atTop (𝓝 ε) := by
    simpa using (((hD.mul_const (η-ε)).mul_const a).const_add ε)
  filter_upwards [hD.eventually_lt_const zero_lt_one,(h t).eventually_lt_const hε,
    (h r).eventually_lt_const hε] with j h₁ h₂ h₃
  have hp := mul_pos (hd j) (sub_pos.mpr he)
  exact ⟨h₁,lt_add_of_pos_right _ (mul_pos hp ht),h₂,lt_add_of_pos_right _ (mul_pos hp hr),h₃⟩

theorem rho (hη : η<1) (he : ε<η) (hu : 0<u) (hd : 0<d) :
    ε<ε+d*(η-ε)*(u+d)⁻¹ ∧ ε+d*(η-ε)*(u+d)⁻¹<1 := by
  have h := sub_pos.mpr he
  refine ⟨lt_add_of_pos_right _ (by positivity),?_⟩
  rw [← div_eq_mul_inv,← lt_sub_iff_add_lt',div_lt_iff₀ (add_pos hu hd)]
  nlinarith only [mul_pos hd (sub_pos.mpr hη),mul_pos hu (sub_pos.mpr (he.trans hη))]

theorem valid (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (h : Safe ε η r t d) :
    PR.Solid (shape n ε η r t d) ∧ 0∈shape n ε η r t d ∧
      volume.real (shape n ε η r t d) ≤ volume.real (box n) := by
  obtain ⟨_,hu,hu',hv,hv'⟩ := h
  refine ⟨OP.center_body (solid hn hε.1 hu hu' hv') _,?_,?_⟩
  · unfold shape NJ.center
    rw [mem_preimage,add_zero]
    exact contains hn hε ⟨hε.1.trans hv,hv'⟩
  rw [shape,OP.center_vol]
  exact measureReal_mono (fun _ h => h.1)
    (show IsCompact (box n) from HB.rect_compact _ _).measure_lt_top.ne

end Planar.BBU
