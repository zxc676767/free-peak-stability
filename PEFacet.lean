import PESweep
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PE
open Dimension NP NJ KY LD LY OD
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M R t : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ}
  {U V : Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

theorem Sweep.add (h : Sweep b U) (h' : Sweep g V) :
    Sweep (fun j p x => b j p x+g j p x) (fun p x => U p x+V p x) := by
  refine ⟨fun j => (h.cont j).add (h'.cont j),?_,fun j p => (h.conc j p).add (h'.conc j p),
    fun l hl _ _ _ _ hp hx => (h.moves l hl hp hx).add (h'.moves l hl hp hx)⟩
  intro j p r hr x
  rw [h.hom j p _ hr,h'.hom j p _ hr,mul_add]

/-- Two half-facets can have different lengths, and a missing half can
be assigned slope zero. A and B are reciprocal lengths. -/
def axis (q : Dual 2) (x : Space 2) (A B : ℝ) (y : Space 2) :=
  max (A*q (y-x)) (-B*q (y-x))

theorem axis_pos (ha : 0≤A) (hb : 0≤B) {q : Dual 2} {x y : Space 2} (hy : 0≤q (y-x)) :
    axis q x A B y = A*q (y-x) :=
  max_eq_left ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hy).trans (mul_nonneg ha hy))

theorem axis_neg (ha : 0≤A) (hb : 0≤B) {q : Dual 2} {x y : Space 2} (hy : q (y-x)≤0) :
    axis q x A B y = -B*q (y-x) :=
  max_eq_right ((mul_nonpos_of_nonneg_of_nonpos ha hy).trans
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hb) hy))

theorem axis_convex (q : Dual 2) (x : Space 2) (A B : ℝ) :
    ConvexOn ℝ univ (axis q x A B) := by
  refine ⟨convex_univ,?_⟩
  intro y _ z _ r s hr hs he
  have hu : r • y+s • z-x=r • (y-x)+s • (z-x) := by
    rw [show r=1-s by linarith only [he]]
    module
  rw [axis,hu,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  refine max_le ?_ ?_
  · rw [mul_add,mul_left_comm A,mul_left_comm A s]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hr)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
  rw [mul_add,mul_left_comm (-B),mul_left_comm (-B) s]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hr)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hs)

def facet (w : Dual 2 → ℝ) (q : Dual 2) (x : Space 2) (A B c d : ℝ)
    (p : Dual 2) (y : Space 2) :=
  w p*(c+d*axis q x A B y)

theorem facet_sweep {w : Dual 2 → ℝ} (hw : Continuous w)
    (hh : ∀ p, ∀ r : ℝ, 0<r → w (r • p)=r*w p) (hn : ∀ p, 0≤w p)
    (q : Dual 2) (x : Space 2) (A B c : ℝ) {d : ℝ} (hd : d≤0) :
    Sweep (fun _ => facet w q x A B c d) (facet w q x A B c d) := by
  apply Sweep.fixed
  · unfold Function.uncurry facet axis
    fun_prop
  · intro p r hr y
    rw [facet,facet,hh p _ hr,mul_assoc]
  intro p
  refine ⟨convex_univ,?_⟩
  intro y _ z _ r s hr hs he
  have hc := (axis_convex q x A B).2 (mem_univ y) (mem_univ z) hr hs he
  rw [smul_eq_mul,smul_eq_mul] at hc
  simp only [facet,smul_eq_mul]
  have hm := mul_le_mul_of_nonpos_left hc (mul_nonpos_of_nonneg_of_nonpos (hn p) hd)
  linarith only [hm,congrArg (fun e => e*(w p*c)) he]

theorem facet_contact {w : Dual 2 → ℝ} (hn : ∀ p, 0≤w p)
    (q : Dual 2) (x : Space 2) (A B d : ℝ) {c : ℝ} (hc : 0≤c) (p : Dual 2) :
    0≤facet w q x A B c d p x := by
  simpa only [facet,axis,sub_self,map_zero,mul_zero,max_self,add_zero] using
    (show 0≤w p*c from mul_nonneg (hn p) hc)

end Planar.PE
