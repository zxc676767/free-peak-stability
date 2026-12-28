import LJLine
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.LJ
open Dimension
variable {n : ℕ} {t : ℝ}
variable {S : Base n} {F G W H D : Space n → ℝ}
open KD (frac ratio_in)

variable {J K U V : Space n → ℝ}

def Covers (S : Base n) (F G U : Space n → ℝ) :=
  ∀ x ∈ S.carrier, ∀ y ∈ S.carrier,
    (1/2:ℝ)*F x+(1/2:ℝ)*G y ≤ U ((1/2:ℝ) • x+(1/2:ℝ) • y)

def loss (F J G K U V : Space n → ℝ) :=
  fun x => U x+V x - ((1/2:ℝ)*(F x+J x)+(1/2:ℝ)*(G x+K x))

theorem chord_affine (z : Space n × Space n) (x y a b : ℝ) (h : a+b=1) :
    blend (a*x+b*y) z = a • blend x z + b • blend y z := by
  rw [show b=1-a by linarith]
  unfold blend
  module

theorem along (hu : ConcaveOn ℝ S.carrier U)
    {z : Space n × Space n} (hx : z.1 ∈ S.carrier) (hy : z.2 ∈ S.carrier) :
    ConcaveOn ℝ KD.I (fun r => U (blend r z)) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x h y k a b ha hb he
  simp only [smul_eq_mul,chord_affine z x y a b he]
  exact hu.2 (blend_mem h hx hy) (blend_mem k hx hy) ha hb he

theorem Covers.along (h : Covers S F G U)
    {z : Space n × Space n} (hx : z.1 ∈ S.carrier) (hy : z.2 ∈ S.carrier) :
    KD.Covers (1/2) (fun r => F (blend r z)) (fun r => G (blend r z))
      (fun r => U (blend r z)) := by
  intro x p y q
  dsimp only
  rw [chord_affine z x y (1-1/2) (1/2) (by ring),show (1:ℝ)-1/2=1/2 by norm_num]
  exact h _ (blend_mem p hx hy) _ (blend_mem q hx hy)

theorem Covers.control (h : Covers S F G U) (j : Covers S J K V)
    (hu : ConcaveOn ℝ S.carrier U) (hv : ConcaveOn ℝ S.carrier V) :
    Control S (fun x => F x-G x) (loss F J G K U V) (fun x => U x+V x) (1/2) := by
  have ht : (1:ℝ)/2∈KD.I := by norm_num [KD.I]
  have h0 (z : Space n × Space n) (hx : z.1 ∈ S.carrier) (hy : z.2 ∈ S.carrier) :
      KD.Control (fun r => F (blend r z)-G (blend r z)) (fun r => loss F J G K U V (blend r z))
        (fun r => U (blend r z)+V (blend r z)) (1/2) := by
    have hh := (h.along hx hy).control (j.along hx hy) ht (LJ.along hu hx hy) (LJ.along hv hx hy)
    unfold KD.loss at hh
    simpa only [loss,show (1:ℝ)-1/2=1/2 by norm_num] using hh
  refine ⟨ht,?_,h0⟩
  intro x hx
  simpa [blend] using (h0 (x,x) hx hx).defect 0 (by norm_num [KD.I])

end Planar.LJ
