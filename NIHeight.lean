import NITranslate
import FSOCap
import FGExpansion

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

structure Motion (n : ℕ) (ι : Type) where
  L : ι → Space n →L[ℝ] ℝ
  h : ι → ℝ
  w : ι → ℝ
  hh : ∀ i, 0 ≤ h i
  hw : ∀ i, 0 ≤ w i
  hk : PR.Solid (cell L h)
  hp : IsCompact (cell L w)
  hf : Fits L h w

namespace Motion
variable (D : Motion n ι) {c : ℝ}

def body (c t : ℝ) := cell D.L (t • D.h + c • D.w)

theorem mix (ha : 0 ≤ a) (hb : 0 ≤ s) (he : a+s=1)
    (hx : x∈D.body c u) (hy : y∈D.body c v) :
    a • x+s • y ∈ D.body c (a*u+s*v) := by
  intro i
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
    (mul_le_mul_of_nonneg_left (hy i) hb)).trans_eq ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination c*D.w i*he

def active (c : ℝ) (x : Space n) := {t : ℝ | 0≤t ∧ x ∈ D.body c t}

theorem active_closed (c : ℝ) (x : Space n) : IsClosed (D.active c x) := by
  have he : D.active c x = Ici 0 ∩ {t : ℝ | ∀ i, D.L i x ≤ t*D.h i+c*D.w i} := rfl
  rw [he,setOf_forall]
  exact isClosed_Ici.inter (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))

def height (c : ℝ) (x : Space n) := sInf (D.active c x)

theorem height_nn (c : ℝ) (x : Space n) : 0≤D.height c x := by
  unfold height
  rcases (D.active c x).eq_empty_or_nonempty with he|he
  · rw [he,Real.sInf_empty]
  exact le_csInf he fun _ h => h.1

theorem height_iff (ht : 0≤t) :
    (D.active c x).Nonempty ∧ D.height c x ≤ t ↔ x∈D.body c t := by
  have hl : BddBelow (D.active c x) := ⟨0, fun _ hu => hu.1⟩
  constructor
  · rintro ⟨he,hh⟩
    have h := ((D.active_closed c x).csInf_mem he hl).2
    intro i
    exact (h i).trans (add_le_add_right (mul_le_mul_of_nonneg_right hh (D.hh i)) (c*D.w i))
  intro hx
  have hm : t∈D.active c x := ⟨ht,hx⟩
  exact ⟨⟨t,hm⟩,csInf_le hl hm⟩

end Motion

end Planar.NI
