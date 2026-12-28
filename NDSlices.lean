import LeastDimension

/-! Vertical sections and their maximal volumes. A supremum suffices:
we need not select a maximizing hyperplane. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND

open Dimension
abbrev Split (n : ℕ) := ℝ × Space n
variable {n : ℕ} {K : Set (Split n)}

def slice (K : Set (Split n)) (x : ℝ) := {y : Space n | (x,y) ∈ K}
def height (K : Set (Split n)) (x : ℝ) := volume.real (slice K x)
def peak (K : Set (Split n)) := sSup (range (height K))
def super (K : Set (Split n)) (h t : ℝ) := {x | t < height K x / h}
def width (K : Set (Split n)) (h t : ℝ) := volume.real (super K h t)

theorem slice_compact (h : IsCompact K) (x : ℝ) : IsCompact (slice K x) := by
  have e : slice K x = Prod.snd '' (K ∩ Prod.fst ⁻¹' {x}) := by
    ext y
    constructor
    · intro hy
      exact ⟨(x,y),⟨hy,rfl⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨hp,he⟩,rfl⟩
      change u = x at he
      subst u
      exact hp
  rw [e]
  exact (h.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd

theorem slice_convex (h : Convex ℝ K) (x : ℝ) : Convex ℝ (slice K x) := by
  intro u hu v hv a b ha hb hab
  have hp := h (show (x,u) ∈ K from hu) (show (x,v) ∈ K from hv) ha hb hab
  change (a*x+b*x,a • u+b • v) ∈ K at hp
  rw [← add_mul,hab,one_mul] at hp
  exact hp

theorem height_integral (h : IsCompact K) :
    Measurable (height K) ∧ Integrable (height K) ∧
      (∫ x, height K x) = volume.real K := by
  let f := K.indicator (fun _ => (1:ℝ))
  have hi : Integrable f ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff h.measurableSet).mpr
      (integrableOn_const.mpr (Or.inr h.measure_lt_top))
  have hm : Measurable f := measurable_const.indicator h.measurableSet
  have e : height K = fun x => ∫ y, f (x,y) := by
    ext x
    have hf : (fun y => f (x,y)) = (slice K x).indicator (fun _ => (1:ℝ)) := by
      ext y
      simp [f,indicator,slice]
    rw [hf,integral_indicator_const _ (slice_compact h x).measurableSet,smul_eq_mul,mul_one]
    rfl
  rw [e]
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,hi.integral_prod_left,?_⟩
  rw [← integral_prod _ hi]
  unfold f
  rw [integral_indicator_const _ h.measurableSet,smul_eq_mul,mul_one]
  rfl

theorem height_le_peak (h : IsCompact K) (x : ℝ) : height K x ≤ peak K := by
  refine le_csSup ?_ (mem_range_self x)
  refine ⟨volume.real (Prod.snd '' K),?_⟩
  rintro _ ⟨y,rfl⟩
  exact measureReal_mono (s₁:=slice K y) (fun z hz => ⟨(y,z),hz,rfl⟩)
    (h.image continuous_snd).measure_lt_top.ne

theorem peak_pos (h : IsCompact K) (hp : 0 < volume.real K) : 0 < peak K := by
  by_contra! hle
  have hz : height K = fun _ => 0 :=
    funext fun x => le_antisymm ((height_le_peak h x).trans hle) measureReal_nonneg
  rw [← (height_integral h).2.2,hz,integral_zero] at hp
  exact lt_irrefl 0 hp

theorem super_nonempty (hp : 0 < peak K) {t : ℝ} (ht : t < 1) :
    (super K (peak K) t).Nonempty := by
  have he := mul_lt_of_lt_one_left hp ht
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (range_nonempty (height K)) he
  exact ⟨x,(lt_div_iff₀ hp).mpr hx⟩

theorem super_bounded {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    super K h t ⊆ Prod.fst '' K := by
  intro x hx
  have hp : 0 < height K x := (mul_pos ht hh).trans ((lt_div_iff₀ hh).mp hx)
  have hn : (slice K x).Nonempty := by_contra fun hn => by
    simp [height,not_nonempty_iff_eq_empty.mp hn] at hp
  obtain ⟨y,hy⟩ := hn
  exact ⟨(x,y),hy,rfl⟩

end Planar.ND