import NAResult
import NLPair
import FGVolume

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NL
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}

/-- The crossing area moments depend only on the prescribed bodies. -/
def moments (s u v : ℝ) (A B : Set (Space n)) (j : ℕ) :=
  ∫ y in Ioi (0:ℝ), Real.exp (-y)*volume.real (bridge A B (frac s u v y))*y^j

def peak (s u v : ℝ) (A B : Set (Space n)) := (moments s u v A B 0)⁻¹

def energy (s u v : ℝ) (A B : Set (Space n)) := FG.vgap n s (moments s u v A B)

theorem Pair.peak_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0<u) (hv : u<v)
    (h : Pair s u v A B) : M (build s u v A B) = peak s u v A B := by
  rw [(build_pair hn hs hu hv h.first h.last h.nested h.start).2.1,peak,mass,moments]
  simp only [sectionAt,frac,pow_zero,mul_one]

theorem Pair.energy_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0<u) (hv : u<v)
    (h : Pair s u v A B) : V.errorV s (build s u v A B) = energy s u v A B := by
  obtain ⟨hf,_,he⟩ := build_pair hn hs hu hv h.first h.last h.nested h.start
  let P := fun y => volume.real (bridge A B (frac s u v y))
  have hp (y : ℝ) (hy : 0<y) : volume.real (level (build s u v A B) y) = 1 * P y := by
    rw [he _ hy.le,one_mul]
  rw [(FG.volume_rules hn hs hf hp).2,energy]
  have hm : BP.moment 1 P = moments s u v A B := by
    funext j
    simp only [BP.moment,P,pow_one,moments]
  rw [hm]

theorem Pair.cost_eq_tv (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0<u) (hv : u<v)
    (h : Pair s u v A B) (hg : Law s g) :
    NA.cost s u v (M (build s u v A B)) A B g = BL.tv (build s u v A B) g := by
  obtain ⟨hf,_,he⟩ := build_pair hn hs hu hv h.first h.last h.nested h.start
  let f := build s u v A B
  have heq : priceGap s u v (M f) A B g =ᵐ[volume] HI.gap (M f) f g := by
    filter_upwards [show ∀ᵐ y : ℝ, y ≠ 0 from by rw [ae_iff];simp] with y hy
    rw [priceGap,HI.gap_slice hf.M_eq.1 hf hg]
    have hh : family s u v A B y = level f y := by
      rcases lt_or_gt_of_ne hy with hy|hy
      · rw [family,if_neg (not_lt.mpr hy.le)]
        symm
        apply Set.eq_empty_of_forall_not_mem
        intro p hp
        have ht := lt_mul_of_one_lt_right hf.M_eq.1 (Real.one_lt_exp_iff.mpr (neg_pos.mpr hy))
        exact (not_le.mpr ht) (le_trans hp (hf.M_eq.2 p))
      rw [family,if_pos hy]
      exact (he y hy.le).symm
    rw [hh]
    rfl
  change (∫ y, priceGap s u v (M f) A B g y)/2 = BL.tv f g
  rw [integral_congr_ae heq,(HI.height_tv hf.M_eq.1 hf hg).2]
  ring

theorem Pair.value_eq_dist (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hu : 0<u) (hv : u<v)
    (h : Pair s u v A B) :
    NA.value s u v (M (build s u v A B)) A B = FP.dist s (build s u v A B) := by
  unfold NA.value FP.dist
  apply congrArg sInf
  ext c
  constructor
  · rintro ⟨g,hg,he,hc⟩
    exact ⟨g,hg,he,(h.cost_eq_tv hn hs hu hv hg).symm.trans hc⟩
  rintro ⟨g,hg,he,hc⟩
  exact ⟨g,hg,he,(h.cost_eq_tv hn hs hu hv hg).trans hc⟩

end Planar.NL
