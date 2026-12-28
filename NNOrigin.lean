import NNZero

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

variable [Fintype ι] {A : ι → Space (n+2) →L[ℝ] ℝ} {q : Space (n+2)}

/-- The origin may lie outside the initial polytope. The first two
coefficients are translation invariant before any normalization. -/
theorem arbitrary_origin (hk : PR.Solid (cell A h)) (hp : ∀ i, A i q<h i)
    (hi : ∀ i, Facet A h i) (F : ∀ i, Frame (A i)) (d : ι → ℝ) :
    0≤energy F h d ∧
    (energy F h d=0 ↔ ∃ z, ∀ i, d i=mean F h d*h i+A i z) := by
  let b := off A h q
  have hb : ∀ i, 0<b i := fun i => sub_pos.mpr (hp i)
  have hc : IsCompact (cell A b) := by
    unfold b
    rw [off_cell]
    exact hk.compact.image (continuous_const.add continuous_id)
  have hv : volume.real (cell A b)=volume.real (cell A h) := by
    unfold b
    rw [off_cell,PR.vol_translate]
  have hk' : PR.Solid (cell A b) := ⟨hc,NI.convex ..,by rw [hv];exact hk.pos⟩
  have hp' : ∀ i, A i 0<b i := by intro i;rw [map_zero];exact hb i
  have hi' : ∀ i, Facet A b i := by
    intro i
    obtain ⟨x,hx,hx'⟩ := hi i
    refine ⟨x-q,by rw [map_sub,hx];rfl,?_⟩
    intro j hj
    rw [map_sub]
    exact sub_lt_sub_right (hx' j hj) _
  have he (t : ℝ) : volume.real (cell A (b+t • d))=volume.real (cell A (h+t • d)) := by
    have hx : b+t • d=off A (h+t • d) q := by
      ext i
      simp only [b,off,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hx,off_cell,PR.vol_translate]
  obtain ⟨P,hP⟩ := original hk.compact hp d
  have hQ : Local (fun t => volume.real (cell A (b+t • d))) P :=
    ⟨hP.1.trans (he 0).symm,hP.2.mono fun t ht => ht.trans (he t).symm⟩
  obtain ⟨ha,hd⟩ := ridge_formula hk.compact hp hi F hP
  obtain ⟨ha',hd'⟩ := ridge_formula hc hp' hi' F hQ
  have hm : mean F b d=mean F h d := by rw [mean,mean,hv,←ha',ha]
  have hn : energy F b d=energy F h d := by rw [energy,energy,hm,mixed,mixed,hv,←hd',hd]
  have hh := fun i => (hb i).le
  rw [←hn,zero_iff hk' hp' hi' hh,hm]
  refine ⟨(density hk' hp' hi' hh F d).1,?_⟩
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z-mean F h d • q,?_⟩
    intro i
    rw [map_sub,map_smul,smul_eq_mul,hz]
    unfold b off
    ring
  rintro ⟨z,hz⟩
  refine ⟨z+mean F h d • q,?_⟩
  intro i
  rw [map_add,map_smul,smul_eq_mul,hz]
  unfold b off
  ring

end Planar.NN
