import NNBound
import NNPerturb

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

def step (D : ι → Space (n+1) →L[ℝ] ℝ) (h d w : ι → ℝ) (t : ℝ) :=
  (volume.real (cell D (h+t • w))-volume.real (cell D (h+t • d)))/t

namespace Frame
variable [Finite ι] (F : Frame (D i)) {q : Space (n+1)}

theorem increase (hk : IsCompact (cell D h)) (hp : ∀ j, D j q<h j)
    (hi : Facet D h i) (hd : d i≤w i) (he : ∀ j, j≠i → d j=w j) :
    Tendsto (step D h d w) (𝓝[>] 0) (𝓝 ((w i-d i)*F.area h)) := by
  obtain ⟨p,hp'⟩ := F.strict hi
  let l := fun j => min (F.ht d j) (F.ht w j)
  let u := fun j => max (F.ht d j) (F.ht w j)
  let g := fun (b : {j // j≠i} → ℝ) (t : ℝ) => (w i-d i)*volume.real (cell F.rows (F.ht h+t • b))/F.jac
  have hg (b : {j // j≠i} → ℝ) :
      Tendsto (g b) (𝓝[>] 0) (𝓝 ((w i-d i)*F.area h)) := by
    rw [area,←mul_div_assoc]
    exact ((perturb (F.compact hk) hp' b).const_mul _).div_const _
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), g l t ≤ step D h d w t ∧ step D h d w t ≤ g u t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0<t at ht
    have hd' : (h+t • d) i≤(h+t • w) i := add_le_add_left (mul_le_mul_of_nonneg_left hd ht.le) _
    have he' : ∀ j, j≠i → (h+t • d) j=(h+t • w) j := by
      intro j hj
      simp [he j hj]
    have hl : ∀ j, (F.ht h+t • l) j ≤ F.ht (h+t • d) j ∧ (F.ht h+t • l) j ≤ F.ht (h+t • w) j := by
      rw [F.linear,F.linear]
      exact fun j => ⟨add_le_add_left (mul_le_mul_of_nonneg_left (min_le_left ..) ht.le) _,
        add_le_add_left (mul_le_mul_of_nonneg_left (min_le_right ..) ht.le) _⟩
    have hu : ∀ j, F.ht (h+t • d) j ≤ (F.ht h+t • u) j ∧ F.ht (h+t • w) j ≤ (F.ht h+t • u) j := by
      rw [F.linear,F.linear]
      exact fun j => ⟨add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left ..) ht.le) _,
        add_le_add_left (mul_le_mul_of_nonneg_left (le_max_right ..) ht.le) _⟩
    obtain ⟨hl',hu'⟩ := F.slab_bound (compact_any hk hp _) (compact_any hk hp _) hd' he' hl hu
      (compact_any (F.compact hk) hp' _)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hl' hu'
    unfold step g
    exact ⟨(div_le_div_iff₀ F.pos ht).mpr (by linarith only [hl']),
      (div_le_div_iff₀ ht F.pos).mpr (by linarith only [hu'])⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hg l) (hg u)
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem single (hk : IsCompact (cell D h)) (hp : ∀ j, D j q<h j)
    (hi : Facet D h i) (he : ∀ j, j≠i → d j=w j) :
    Tendsto (step D h d w) (𝓝[>] 0) (𝓝 ((w i-d i)*F.area h)) := by
  rcases le_total (d i) (w i) with hd|hd
  · exact F.increase hk hp hi hd he
  have hu := (F.increase hk hp hi hd (fun j hj => (he j hj).symm)).neg
  rw [←neg_mul,neg_sub] at hu
  exact hu.congr fun t => by unfold step;rw [←neg_div,neg_sub]

end Frame

end Planar.NN
