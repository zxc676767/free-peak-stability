import BDMCover
import BDMPower
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDM
open Dimension HG
variable {n : ℕ} {u v w A B C d β r : ℝ} {K P Q U : Set (Space n)}
  {x a : Space n} {W : ℝ → Set (Space n)}

/-- Pass through a common outer shell. Its excess volume over either
body is bounded by a difference of powers, uniformly down to height zero. -/
theorem uniform (hn : 0<n) (hk : PR.Solid K) (hp : PR.Solid P)
    (hA : 0<A) (ha : ∀ z∈P ∪ BL.shell K x β, a+A⁻¹ • z∈K)
    (hu : 0<u) (hd : 0<d) (hd' : (A+|β|)*d≤1) :
    delta (u • K+d • P) (BDD.shell K (d • x) (u+β*d))
      ≤ (2*n*(A+|β|)*volume.real K)*d*(u+1)^n := by
  let O := BL.shell K (-((A*d) • a)) (u+A*d)
  have h₁ : u • K+d • P ⊆ O :=
    cover hk hA (fun z hz => ha z (Or.inl hz)) hu hd
  have h₂ : BDD.shell K (d • x) (u+β*d) ⊆ O :=
    (include_shell K x u d β).trans (cover hk hA (fun z hz => ha z (Or.inr hz)) hu hd)
  have hI := (hk.compact.smul u).add (hp.compact.smul d)
  have hJ := compact_shell hk (d • x) (u+β*d)
  have hO : IsCompact O := BL.shell_compact hk _ _
  have hv := add_pos hu (mul_pos hA hd)
  have hw : 0 ≤ max (u+β*d) 0 := le_max_right _ _
  have hh := delta_triangle hI hO hJ
  rw [NA.nested_delta hI hO h₁,delta_symm O _,NA.nested_delta hJ hO h₂,
    volume_shell hn] at hh
  unfold O at hh
  rw [BL.shell_vol _ _ hv.le] at hh
  have h₃ : A*d ≤ (A+|β|)*d :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hd.le
  have h₄ := mul_le_mul_of_nonneg_right (le_abs_self β) hd.le
  have h₅ := mul_le_mul_of_nonneg_right (neg_le_abs β) hd.le
  have h₆ : 0 ≤ (A+|β|)*d := (mul_pos hA hd).le.trans h₃
  have hr : 1≤u+1 := le_add_of_nonneg_left hu.le
  have hv' : u+A*d≤u+1 := add_le_add le_rfl (h₃.trans hd')
  have hw' : max (u+β*d) 0≤u+1 :=
    max_le (by linarith only [hd',h₄,mul_pos hA hd]) (zero_le_one.trans hr)
  have hvw : u+A*d-max (u+β*d) 0≤(A+|β|)*d :=
    by linarith only [h₅,le_max_left (u+β*d) 0]
  have he₁ := powers hv.le hu.le hr hv' (le_add_of_nonneg_right zero_le_one)
    h₆ (by linarith only [h₃]) n
  have he₂ := powers hv.le hw hr hv' hw' h₆ hvw n
  linarith only [hh,lower_volume hk hp hu d,mul_le_mul_of_nonneg_right he₁ hk.pos.le,
    mul_le_mul_of_nonneg_right he₂ hk.pos.le]

end Planar.BDM
