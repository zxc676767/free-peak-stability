import NNNull

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

namespace Frame
variable [Finite ι] (F : Frame (D i)) {q : Space (n+1)}

theorem increase_all (hk : IsCompact (cell D h)) (hp : ∀ j, D j q<h j)
    (hi : Facet D h i ∨ volume.real (cell F.rows (F.ht h))=0) (hd : d i≤w i) (he : ∀ j, j≠i → d j=w j) :
    Tendsto (step D h d w) (𝓝[>] 0) (𝓝 ((w i-d i)*F.area h)) := by
  let a := fun j => if j=i then D i q else h j
  have hc := F.compact (compact_any hk hp a)
  have hp' : ∀ j, F.rows j (F.e q).2<F.ht a j := by
    intro j
    rw [Frame.ht,lt_sub_iff_add_lt,←F.eq_j]
    simp only [a,if_pos rfl,if_neg j.2,←F.eq,Prod.mk.eta,ContinuousLinearEquiv.symm_apply_apply]
    exact hp _
  have cv (b : {j // j≠i} → ℝ) : Tendsto
      (fun t => volume.real (cell F.rows (F.ht h+t • b))) (𝓝[>] (0:ℝ))
      (𝓝 (volume.real (cell F.rows (F.ht h)))) := by
    rcases hi with hh|hh
    · obtain ⟨p,hp''⟩ := F.strict hh
      exact perturb (F.compact hk) hp'' b
    rw [hh]
    exact null_limit hc hp' hh b
  let l := fun j => min (F.ht d j) (F.ht w j)
  let u := fun j => max (F.ht d j) (F.ht w j)
  let g := fun (b : {j // j≠i} → ℝ) (t : ℝ) => (w i-d i)*volume.real (cell F.rows (F.ht h+t • b))/F.jac
  have hg (b : {j // j≠i} → ℝ) :
      Tendsto (g b) (𝓝[>] 0) (𝓝 ((w i-d i)*F.area h)) := by
    rw [area,←mul_div_assoc]
    exact ((cv b).const_mul _).div_const _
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
      (compact_any hc hp' _)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hl' hu'
    unfold step g
    exact ⟨(div_le_div_iff₀ F.pos ht).mpr (by linarith only [hl']),
      (div_le_div_iff₀ ht F.pos).mpr (by linarith only [hu'])⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hg l) (hg u)
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem single_all (hk : IsCompact (cell D h)) (hp : ∀ j, D j q<h j)
    (hi : Facet D h i ∨ volume.real (cell F.rows (F.ht h))=0) (he : ∀ j, j≠i → d j=w j) :
    Tendsto (step D h d w) (𝓝[>] 0) (𝓝 ((w i-d i)*F.area h)) := by
  rcases le_total (d i) (w i) with hd|hd
  · exact F.increase_all hk hp hi hd he
  have hu := (F.increase_all hk hp hi hd (fun j hj => (he j hj).symm)).neg
  rw [←neg_mul,neg_sub] at hu
  exact hu.congr fun t => by unfold step;rw [←neg_div,neg_sub]

end Frame

end Planar.NN
