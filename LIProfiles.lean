import LISlice
import LIRegular
import LIArea

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LI

variable {n : ℕ} {A B : Set (E n)} {x y : Z n} {a b t u v z : ℝ}

theorem shift_slice (hb : IsCompact B) (cb : Convex ℝ B) (z : ℝ) (hx : x∈base B) :
    Prod.mk x ⁻¹' ((fun p : E n => ((0:Z n),z)+p) '' B) =
      Icc (z-lo B x) (z+hi B x) := by
  ext t
  constructor
  · rintro ⟨⟨a,b⟩,hp,he⟩
    have he₁ : (0:Z n)+a=x := congrArg Prod.fst he
    have he₂ : z+b=t := congrArg Prod.snd he
    rw [zero_add] at he₁
    subst a
    obtain ⟨hl,hu⟩ := (slice hb cb hx b).mp hp
    rw [mem_Icc]
    constructor <;> linarith only [he₂,hl,hu]
  rintro ⟨hl,hu⟩
  refine ⟨(x,t-z),(slice hb cb hx _).mpr ?_,?_⟩
  · rw [mem_Icc]
    constructor <;> linarith only [hl,hu]
  exact Prod.ext (zero_add x) (by change z+(t-z)=t;ring)

theorem shift_integrable (ha : IsCompact A) (hb : IsCompact B)
    (h : base A = base B) (z : ℝ) :
    IntegrableOn (fun x =>
      |hi A x-hi B x-z| + |lo A x-lo B x+z|) (base A) := by
  have hz : IntegrableOn (fun _ : Z n => z) (base A) :=
    integrableOn_const.mpr (Or.inr (base_compact ha).measure_lt_top)
  have hu : IntegrableOn (hi B) (base A) := h.symm ▸ intHi hb
  have hl : IntegrableOn (lo B) (base A) := h.symm ▸ intLo hb
  exact (((intHi ha).integrable.sub hu).sub hz).abs.add
    (((intLo ha).integrable.sub hl).add hz).abs

/-- A one-sided estimate with unrestricted vertical translation.
The two fibers need not intersect. -/
theorem translated (ha : IsCompact A) (ca : Convex ℝ A)
    (hb : IsCompact B) (cb : Convex ℝ B) (h : base A = base B) (z : ℝ) :
    volume.real (A \ ((fun p : E n => ((0:Z n),z)+p) '' B)) ≤
      ∫ x in base A, |hi A x-hi B x-z| + |lo A x-lo B x+z| := by
  let D := A \ ((fun p : E n => ((0:Z n),z)+p) '' B)
  have hd : MeasurableSet D := ha.measurableSet.diff
    (hb.image (show Continuous (fun p : E n => ((0:Z n),z)+p) by fun_prop)).measurableSet
  obtain ⟨hi',he⟩ := area_on hd diff_subset ha
  refine he.symm.le.trans (setIntegral_mono_on hi' (shift_integrable ha hb h z)
    (base_compact ha).measurableSet ?_)
  intro x hx
  have hx' : x∈base B := by rwa [← h]
  have hs : Prod.mk x ⁻¹' A = Icc (-lo A x) (hi A x) := Set.ext (slice ha ca hx)
  dsimp only [length,D]
  rw [preimage_diff,hs,shift_slice hb cb z hx']
  refine (KG.interval_diff _ _ _ _).trans_eq ?_
  rw [abs_sub_comm (-lo A x)]
  congr 2 <;> ring

end Planar.LI
