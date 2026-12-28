import BADHull
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAD
open Dimension ND NP NJ OP OT OQ BL HG
variable {n : ℕ} {A B C K Y : Set (Space n)} {a r b c t l d : ℝ}
  {S H J U : ℕ → Set (Space n)} {δ : ℕ → ℝ} {F : Dir n → ℝ}
  {ω : Dir n} {p : Dual n}

variable {x z : Space n} {D M q : ℝ}

/-- A translated trial at a small height is compared through a common larger shell. -/
theorem cover (h : PR.Solid K) (hr : 0<r) (hb : closedBall 0 r ⊆ K)
    (ha : 0<a) (ht : 0<t) (hz : ‖z‖≤a*r) (hl : t≤1+a) :
    shell K z t ⊆ shell K 0 (1+2*a) := by
  have h0 := hb (mem_closedBall_self hr.le)
  have hx : a⁻¹ • z ∈ K := by
    apply hb
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
      inv_mul_le_iff₀ ha]
    exact hz
  apply Set.Subset.trans _ (shell_mono h h0 (add_pos ha ht) (by linarith : a+t≤1+2*a))
  rintro _ ⟨u,hu,rfl⟩
  have hp := add_pos ha ht
  refine ⟨_,h.convex hx hu (div_pos ha hp).le (div_pos ht hp).le
    (by rw [←add_div,div_self hp.ne']),?_⟩
  dsimp only
  rw [zero_add,smul_add,smul_smul,smul_smul (a+t),mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ hp.ne',smul_inv_smul₀ ha.ne']

theorem shell_bound (h : PR.Solid K) (hr : 0<r) (hb : closedBall 0 r ⊆ K)
    (ha : 0<a) (ht : 0<t) (hz : ‖z‖≤a*r) (hl : t≤1+a) :
    delta K (shell K z t) ≤ ((1+2*a)^n-1+((1+2*a)^n-t^n))*volume.real K := by
  have h0 := hb (mem_closedBall_self hr.le)
  have hi : K⊆shell K 0 (1+2*a) := by
    have he : shell K 0 1=K := by simp [BL.shell]
    simpa only [he] using shell_mono (z:=0) h h0 zero_lt_one (by linarith : 1≤1+2*a)
  have hc := shell_compact h (0 : Space n) (1+2*a)
  have hy := shell_compact h z t
  have he := delta_triangle h.compact hc hy
  rw [NA.nested_delta h.compact hc hi,delta_symm (shell K 0 _) (shell K z _),
    NA.nested_delta hy hc (cover h hr hb ha ht hz hl),shell_vol _ _ ht.le,
    shell_vol K 0 (by positivity : 0≤1+2*a)] at he
  linarith only [he]

end Planar.BAD
