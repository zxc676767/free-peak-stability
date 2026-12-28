import NITranslate
import NIFan
import PRModel

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable [Finite ι] {D : ι → Space (n+1) →L[ℝ] ℝ}

theorem origin_poly (ih : Rule n) (hh : IsCompact (cell D h)) (hw : IsCompact (cell D w))
    (hf : Fits D h w) (hh' : ∀ i, 0≤h i) (hw' : ∀ i, 0≤w i) :
    Poly (n+1) (fun t => volume.real (cell D (h+t • w))) := by
  let T := {i | 0<h i ∨ 0<w i}
  have ht : T.Finite := Set.toFinite _
  have hp : ∀ i∈T, ∀ t>0, 0<h i+t*w i := by
    rintro i (ha|hb) t hu
    · exact add_pos_of_pos_of_nonneg ha (mul_nonneg hu.le (hw' i))
    exact add_pos_of_nonneg_of_pos (hh' i) (mul_pos hu hb)
  refine (pieces_poly ih hh hw hf ht hp ∅).congr ?_
  intro t hu
  have hc : IsCompact (cell D (h+t • w)) := by rw [hf t hu];exact hh.add (hw.smul _)
  have hn : ∀ i, 0≤(h+t • w) i := fun i => add_nonneg (hh' i) (mul_nonneg hu.le (hw' i))
  have he : ∀ i, i∈T ↔ 0<(h+t • w) i := by
    intro i
    refine ⟨fun hi => hp i hi t hu,?_⟩
    change 0<h i+t*w i → 0<h i ∨ 0<w i
    intro he
    by_contra! hk
    exact not_le.mpr he (add_nonpos hk.1 (mul_nonpos_of_nonneg_of_nonpos hu.le hk.2))
  rw [pieces_eq hc hn ht he]

/-- The entire volume polynomial, also allowing repeated or redundant
inequalities and degenerate intermediate sections. -/
theorem polynomial (n : ℕ) : Rule n := by
  induction n with
  | zero =>
    intro ι _ L h w _ _ hf
    refine (Poly.const 0 (volume.real (cell L h + (1:ℝ) • cell L w))).congr ?_
    intro t ht
    have he : (1:ℝ) • cell L w=t • cell L w := by
      ext x
      constructor <;> rintro ⟨y,hy,_⟩ <;> exact ⟨y,hy,Subsingleton.elim ..⟩
    rw [hf _ ht,he]
  | succ n ih =>
    intro ι _ L h w hh hw hf
    rcases (cell L h).eq_empty_or_nonempty with h₀|⟨p,hp⟩
    · refine (Poly.const _ 0).congr ?_
      intro t ht
      simp [hf t ht,h₀,Measure.real]
    rcases (cell L w).eq_empty_or_nonempty with h₀|⟨q,hq⟩
    · refine (Poly.const _ 0).congr ?_
      intro t ht
      simp [hf t ht,h₀,Measure.real]
    have hh' : IsCompact (cell L (off L h p)) := by
      rw [off_cell];exact hh.image (continuous_const.add continuous_id)
    have hw' : IsCompact (cell L (off L w q)) := by
      rw [off_cell];exact hw.image (continuous_const.add continuous_id)
    refine (origin_poly ih hh' hw' (hf.shift p q)
      (fun i => sub_nonneg.mpr (hp i)) (fun i => sub_nonneg.mpr (hq i))).congr ?_
    intro t ht
    rw [←off_add,off_cell,PR.vol_translate]

end Planar.NI
