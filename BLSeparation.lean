import BPBase
import BLProjection
import BLChebyshev
import CXRigid

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

/-- Comparison with any exponential gauge at the very same peak. -/
def Gauge (k : ℝ) (g : Space n → ℝ) :=
  Law 0 g ∧ M g = k ∧ ∃ z, LinearLevels 0 g z

def distance (f : Space n → ℝ) :=
  sInf {v : ℝ | ∃ g, Gauge (M f) g ∧ v = tv f g}

theorem gauge_iff (hn : 0 < n) : Gauge k g ↔ Law 0 g ∧ M g = k ∧ mean g = n := by
  have hs : 0 < 1+(n:ℝ)*0 := by simp
  rw [← mu_log n]
  constructor
  · rintro ⟨hg,hm,z,hz⟩
    exact ⟨hg,hm,hg.mean_of_linear hn hs hz⟩
  · rintro ⟨hg,hm,he⟩
    obtain ⟨z,hz⟩ := hg.attained
    exact ⟨hg,hm,z,hg.linear_of_mean hn hs he hz⟩

theorem gauge_exists (hn : 0 < n) (hk : 0 < k) : ∃ g : Space n → ℝ, Gauge k g := by
  obtain ⟨g,hg,he,hm,_⟩ := (endpoints hn (s:=0) (by simp) hk).2
  exact ⟨g,(gauge_iff hn).mpr ⟨hg,he,hm.trans (mu_log _)⟩⟩

theorem distance_le (hn : 0 < n) (hf : Law 0 f) : distance f ≤ 1 := by
  obtain ⟨g,hg⟩ := gauge_exists hn hf.M_eq.1
  refine le_trans (csInf_le ?_ (show tv f g ∈ {v | ∃ u, Gauge (M f) u ∧ v = tv f u}
    from ⟨g,hg,rfl⟩)) (tv_le hf hg.1)
  refine ⟨0,?_⟩
  rintro _ ⟨u,_,rfl⟩
  exact div_nonneg (integral_nonneg fun _ => abs_nonneg _) zero_le_two

theorem separation (hn : 0 < n) (hf : Law 0 f) {θ : ℝ} (ht : θ < 1)
    (hm : mean f = θ*(n:ℝ)) :
    1 - 8*((n:ℝ)+1) / ((1-θ)*(n:ℝ))^2 ≤ distance f := by
  let r := (1-θ)*(n:ℝ)/2
  let t := θ*(n:ℝ)+1+r
  have hr : 0 < r := half_pos (mul_pos (sub_pos.mpr ht) (by exact_mod_cast hn))
  obtain ⟨g,hg⟩ := gauge_exists hn hf.M_eq.1
  refine le_csInf ⟨tv f g,g,hg,rfl⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨h,he,hv⟩ := (gauge_iff hn).mp hu
  have h1 := (chebyshev (t:=t) hf hn hr).1 (by rw [hm])
  have h2 := (chebyshev (t:=t) h hn hr).2 (by rw [hv]; unfold t r; linarith)
  have h3 := projection hf h he.symm t
  have h4 : 8*((n:ℝ)+1) / ((1-θ)*(n:ℝ))^2 = 2*(((n:ℝ)+1)/r^2) := by
    unfold r
    rw [div_pow,div_div_eq_mul_div]
    ring
  rw [h4]
  linarith only [h1,h2,h3]

end Planar.BL
