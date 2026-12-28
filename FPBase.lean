import VFree
import VSharp
import TPPaper

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FP
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}

def dist (s : ℝ) (f : Space n → ℝ) :=
  sInf {v : ℝ | ∃ g : Space n → ℝ, Law s g ∧ BL.mean g = Center.mu n s ∧ BL.tv f g = v}

def modulus (n : ℕ) (s ε : ℝ) :=
  sSup {v : ℝ | ∃ f : Space n → ℝ, Law s f ∧ V.errorV s f ≤ ε ∧ dist s f = v}

theorem tv_nonneg (f g : Space n → ℝ) : 0 ≤ BL.tv f g :=
  div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)

theorem upper (hg : Law s g) (he : BL.mean g = Center.mu n s) : dist s f ≤ BL.tv f g := by
  refine csInf_le ?_ ⟨g,hg,he,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨q,_,_,rfl⟩
  exact tv_nonneg _ _

theorem lower (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hb : ∀ g : Space n → ℝ, Law s g → BL.mean g = Center.mu n s → b ≤ BL.tv f g) :
    b ≤ dist s f := by
  obtain ⟨_,_,_,_,_,_,hg,_,he,_⟩ := TD.attained h hn hs
  refine le_csInf ⟨_,_,hg,he,rfl⟩ ?_
  rintro _ ⟨q,hq,hm,rfl⟩
  exact hb q hq hm

theorem bounds (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    0 ≤ dist s f ∧ dist s f ≤ TD.dist s f := by
  obtain ⟨_,_,_,_,_,_,hg,_,he,hv⟩ := TD.attained h hn hs
  exact ⟨lower h hn hs (fun q _ _ => tv_nonneg f q), (upper hg he).trans_eq hv⟩

end Planar.FP
