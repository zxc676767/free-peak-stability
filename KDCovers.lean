import KDTel

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KD


variable {x y z a b t u v r p q : ℝ} {W F G H D : ℝ → ℝ}
variable {J K U V : ℝ → ℝ}

def Covers (t : ℝ) (F G U : ℝ → ℝ) :=
  ∀ x ∈ I, ∀ y ∈ I, (1-t)*F x+t*G y ≤ U ((1-t)*x+t*y)

def loss (t : ℝ) (F J G K U V : ℝ → ℝ) :=
  fun x => U x+V x - ((1-t)*(F x+J x)+t*(G x+K x))

theorem Covers.diag (h : Covers t F G U) (hx : x ∈ I) :
    (1-t)*F x+t*G x ≤ U x := by
  simpa only [show (1-t)*x+t*x=x by ring] using h x hx x hx

theorem Covers.control (h : Covers t F G U) (j : Covers t J K V) (ht : t ∈ I)
    (hu : ConcaveOn ℝ I U) (hv : ConcaveOn ℝ I V) :
    Control (fun x => F x-G x) (loss t F J G K U V) (fun x => U x+V x) t := by
  have hp (x : ℝ) (hx : x ∈ I) : 0 ≤ loss t F J G K U V x := by
    unfold loss
    linarith only [h.diag hx,j.diag hx]
  refine ⟨ht, hu.add hv, hp, ?_⟩
  intro x hx y hy
  have hs := hv.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [smul_eq_mul] at hs
  have hD (z : ℝ) (hz : z ∈ I) : U z-((1-t)*F z+t*G z) ≤ loss t F J G K U V z := by
    unfold loss
    linarith only [j.diag hz]
  have h1 := (mul_le_mul_of_nonneg_left (hD x hx) (sub_nonneg.mpr ht.2)).trans
    (mul_le_of_le_one_left (hp x hx) (sub_le_self _ ht.1))
  have h2 := (mul_le_mul_of_nonneg_left (hD y hy) ht.1).trans
    (mul_le_of_le_one_left (hp y hy) ht.2)
  dsimp only [gap]
  linarith only [h x hx y hy,hs,h1,h2]

theorem loss_symm (t : ℝ) (F J G K U V : ℝ → ℝ) :
    loss t J F K G V U = loss t F J G K U V := by
  ext x
  unfold loss
  ring
end Planar.KD
