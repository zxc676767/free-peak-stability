import NNGeneral
import NNInterior

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

variable [Fintype ι] {q : Space (n+1)}

def weight (D : ι → Space (n+1) →L[ℝ] ℝ) (h : ι → ℝ) (i : ι) :=
  if hi : D i ≠0 then (Classical.choice (frame_exists hi)).area h else 0

theorem one_row (hk : IsCompact (cell D h)) (hp : ∀ i, D i q<h i)
    (hn : ∀ i, ∀ F : Frame (D i), Proper F.rows (F.ht h))
    (he : ∀ j, j≠i → d j=w j) :
    Tendsto (step D h d w) (𝓝[>] 0) (𝓝 ((w i-d i)*weight D h i)) := by
  by_cases hi : D i≠0
  · rw [weight,dif_pos hi]
    let F := Classical.choice (frame_exists hi)
    exact F.single_all hk hp (F.alternative hk (hn i F)) he
  have hz : D i=0 := not_not.mp hi
  rw [weight,dif_neg hi,mul_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [strict_near hp d,strict_near hp w] with t ht hu
  have h₁ (x : Space (n+1)) : D i x≤(h+t • d) i := by
    simpa [hz] using (ht i).le
  have h₂ (x : Space (n+1)) : D i x≤(h+t • w) i := by
    simpa [hz] using (hu i).le
  have hh : cell D (h+t • d)=cell D (h+t • w) := by
    ext x
    constructor
    · intro hx j
      by_cases hj : j=i
      · subst j;exact h₂ x
      simpa [he j hj] using hx j
    intro hx j
    by_cases hj : j=i
    · subst j;exact h₁ x
    simpa [he j hj] using hx j
  rw [step,hh,sub_self,zero_div]

theorem full_partial (hk : IsCompact (cell D h)) (hp : ∀ i, D i q<h i)
    (hi : ∀ i, ∀ F : Frame (D i), Proper F.rows (F.ht h)) (d : ι → ℝ) (S : Finset ι) :
    Tendsto (step D h 0 (mark d S)) (𝓝[>] 0) (𝓝 (∑ i∈S, d i*weight D h i)) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : mark d ∅=0 := by ext; simp [mark]
    rw [he]
    unfold step
    simp [tendsto_const_nhds]
  | @insert i S hn ih =>
    have he : ∀ j, j≠i → mark d S j=mark d (insert i S) j := by
      intro j hj
      simp [mark,hj]
    have ht := one_row hk hp hi he
    rw [show mark d (insert i S) i=d i by simp [mark],
      show mark d S i=0 by simp [mark,hn],sub_zero] at ht
    rw [Finset.sum_insert hn]
    refine (ht.add ih).congr ?_
    intro t
    unfold step
    ring

theorem full_first (hk : IsCompact (cell D h)) (hp : ∀ i, D i q<h i)
    (hi : ∀ i, ∀ F : Frame (D i), Proper F.rows (F.ht h)) (d : ι → ℝ) :
    Tendsto (fun t : ℝ => (volume.real (cell D (h+t • d))-volume.real (cell D h))/t)
      (𝓝[>] 0) (𝓝 (∑ i, d i*weight D h i)) := by
  have hu := full_partial hk hp hi d Finset.univ
  rw [show mark d Finset.univ=d by ext; simp [mark]] at hu
  unfold step at hu
  simpa only [smul_zero,add_zero] using hu

end Planar.NN
