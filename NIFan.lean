import NICover
import NITrace
import NICone
import NIPoly

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

open ND

def Rule (n : ℕ) := ∀ {ι : Type} [Finite ι] (L : ι → Space n →L[ℝ] ℝ) (h w : ι → ℝ),
    IsCompact (cell L h) → IsCompact (cell L w) → Fits L h w →
    Poly n (fun t => volume.real (cell L (h+t • w)))

variable {D : ι → Space (n+1) →L[ℝ] ℝ} [Finite ι]

theorem cone_poly (ih : Rule n) (hh : IsCompact (cell D h)) (hw : IsCompact (cell D w))
    (hf : Fits D h w) {i : ι} (hi : i∈I) (hp : ∀ t>0, 0<h i+t*w i) :
    Poly (n+1) (fun t => volume.real (cone (face D (h+t • w) I))) := by
  by_cases hz : D i = 0
  · refine (Poly.const (n+1) 0).congr ?_
    intro t ht
    have he : cone (face D (h+t • w) I) = {0} := by
      ext x
      constructor
      · rintro (h₀|⟨r,_,y,hy,_⟩)
        · exact h₀
        have he := hy.2 _ hi
        rw [hz] at he
        exact ((hp t ht).ne he).elim
      exact Or.inl
    rw [he]
    simp [Measure.real]
  obtain ⟨E,he,d,hd,hd'⟩ := chart_exists hz
  have h₁ := ih (traceRows D E I) (traceHt D E I i h) (traceHt D E I i w)
    (trace_cp hh) (trace_cp hw) (hf.trace_fit hi he)
  refine (h₁.scale ((∫ u in Ioc (0:ℝ) 1, u^n)/d) (h i) (w i)).congr ?_
  intro t ht
  have hc : IsCompact (cell D (h+t • w)) := by rw [hf t ht];exact hh.add (hw.smul _)
  have hc' := compact_face hc I
  have ha : 0 < (h+t • w) i := hp t ht
  have hu := cone_volume (E:=E) hc' ha (fun x hx => (he x).trans (hx.2 _ hi))
  rw [hd' _ (compact_cone hc')] at hu
  dsimp only
  rw [← trace_linear,trace_eq]
  apply mul_left_cancel₀ hd.ne'
  rw [hu,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp


theorem pieces_poly (ih : Rule n) (hh : IsCompact (cell D h)) (hw : IsCompact (cell D w))
    (hf : Fits D h w) {T : Set ι} (ht : T.Finite)
    (hp : ∀ i∈T, ∀ t>0, 0<h i+t*w i) (I : Set ι) :
    Poly (n+1) (fun t => volume.real (pieces D (h+t • w) I T)) := by
  induction T, ht using Set.Finite.induction_on generalizing I with
  | empty =>
    refine (Poly.const _ 0).congr ?_
    intro t _
    simp [pieces_zero,Measure.real]
  | @insert i T _ ht ind =>
    have hu := hp i (mem_insert _ _)
    have hs := fun j (hj : j ∈ T) => hp j (Or.inr hj)
    refine (cone_poly ih hh hw hf (mem_insert i I) hu).sum_sub
      (ind hs I) (ind hs (insert i I)) ?_
    intro t hpos
    have hc : IsCompact (cell D (h+t • w)) := by rw [hf t hpos]; exact hh.add (hw.smul _)
    have h₁ := compact_cone (compact_face hc (insert i I))
    have h₂ := pieces_cp hc I ht
    have hu' : 0<(h+t • w) i := hu t hpos
    have hs' : ∀ j∈T, 0<(h+t • w) j := fun j hj => hs j hj t hpos
    rw [pieces_ins,← pieces_inter hu' hs']
    exact measureReal_union_add_inter h₂.measurableSet h₁.measure_lt_top.ne h₂.measure_lt_top.ne

end Planar.NI
