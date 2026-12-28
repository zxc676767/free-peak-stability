import BEOUniform
import IACGauge
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEP
open Dimension NP NJ OP OQ BEO
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}
variable {ε : ℕ → ℝ}

theorem support_bound (ha : PR.Solid A) (hR : A⊆closedBall 0 R) (l : Dual n) :
    |supVal A l|≤‖l‖*R := by
  obtain ⟨x,hx,he,_⟩ := sup_bound ha l
  have hh := hR hx
  rw [mem_closedBall,dist_zero_right] at hh
  rw [he]
  exact (l.le_opNorm x).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))

theorem support_lip (ha : PR.Solid A) (hR : A⊆closedBall 0 R) (l q : Dual n) :
    |supVal A l-supVal A q|≤‖l-q‖*R := by
  have hu (l q : Dual n) : supVal A l-supVal A q ≤ ‖l-q‖*R := by
    obtain ⟨x,hx,he,_⟩ := sup_bound ha l
    rw [he]
    exact (sub_le_sub_left (sup_mem ha hx q) _).trans
      ((sup_mem ha hx (l-q)).trans ((le_abs_self _).trans (support_bound ha hR _)))
  rw [abs_sub_le_iff]
  exact ⟨hu l q,by rw [norm_sub_rev];exact hu q l⟩

variable [Nontrivial (Space n)]

theorem field_square (hk : PR.Solid K) (hi : 0∈interior K) (ha : PR.Solid A) :
    MemLp (BEO.field K A) 2 (σ n) :=
  IAC.field_square hk hi (sup_cont ha.compact)

theorem field_int (hk : PR.Solid K) (hi : 0∈interior K) (ha : PR.Solid A) :
    Integrable (BEO.field K A) (σ n) :=
  (field_square hk hi ha).integrable (by norm_num)

/-- No regularity or convergence of the test bodies is needed beyond a common ball. -/
theorem tests (hk : PR.Solid K) (hi : 0∈interior K)
    (ha : ∀ j, PR.Solid (S j)) (h₀ : ∀ j, 0∈interior (S j)) (hS : Near K S)
    (hy : ∀ j, PR.Solid (Y j)) (hR : ∀ j,Y j⊆closedBall 0 R) :
    Close (fun j => BEO.field (S j) (Y j)) (fun j => BEO.field K (Y j)) := by
  obtain ⟨ht,L,hL,h₁,h₂⟩ := hS.normals hk ha hi
  have hu (j) := field_int (ha j) (h₀ j) (hy j)
  have hv (j) := field_int hk hi (hy j)
  have hr : 0≤R := by
    obtain ⟨x,hx⟩ := (hy 0).nonempty
    exact dist_nonneg.trans (mem_closedBall.mp (hR 0 hx))
  refine ⟨hu,⟨hv,fun _ => L*R,integrable_const _,?_⟩,?_⟩
  · filter_upwards [h₁] with ω hω j
    exact (support_bound (hy j) (hR j) _).trans (mul_le_mul_of_nonneg_right hω hr)
  rw [←integral_zero (Dir n) ℝ (μ:=σ n)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => L*R+L*R)
    (Eventually.of_forall fun j => ((hu j).sub (hv j)).abs.1) ?_ (integrable_const _) ?_
  · filter_upwards [h₂] with j hj
    filter_upwards [h₁,hj] with ω hw hw'
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub ..).trans (add_le_add
      ((support_bound (hy j) (hR j) _).trans (mul_le_mul_of_nonneg_right hw' hr))
      ((support_bound (hy j) (hR j) _).trans (mul_le_mul_of_nonneg_right hw hr)))
  filter_upwards [ht] with ω hω
  have hl := ((hω.sub_const (nu K 0 ω)).norm.mul_const R)
  rw [sub_self,norm_zero,zero_mul] at hl
  exact squeeze_zero (fun _ => abs_nonneg _) (fun j => support_lip (hy j) (hR j) _ _) hl

end Planar.BEP
