import NNGradient
import BCWFrame

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDF
open Dimension ND NP BAP BCF BCW
variable {n : ℕ} {d z u v : ℝ} {F K : Set (Space (n+1))}
  {L : Dual (n+1)} {E : NI.Chart n}
variable {ι : Type} [Fintype ι] {l : ι → Dual (n+1)}
  {h m b : ι → ℝ} {i : ι}


def moving (l : ι → Dual (n+1)) (h : ι → ℝ) (i : ι) :=
  face (NI.cell l h) (l i) (h i)

omit [Fintype ι] in
theorem chart_eq (A : NN.Frame (l i)) (h : ι → ℝ) :
    tangential A.e (moving l h i) = NI.cell A.rows (A.ht h) := by
  rw [A.section_eq]
  ext y
  constructor
  · rintro ⟨x,⟨hx,he⟩,rfl⟩
    exact ⟨x,hx,Prod.ext ((A.eq x).trans he) rfl⟩
  rintro ⟨x,hx,hy⟩
  exact ⟨x,⟨hx,(A.eq x).symm.trans (congrArg Prod.fst hy)⟩,congrArg Prod.snd hy⟩

/-- Tangential volume is continuous under arbitrary one-sided linear
changes of all offsets, even when the incidence relations change. -/
theorem area_limit (hk : IsCompact (NI.cell l h)) (hi : NI.Facet l h i)
    (A : NN.Frame (l i)) (b : ι → ℝ) :
    Tendsto (fun t : ℝ => volume.real (tangential A.e (moving l (h+t • b) i)))
      (𝓝[>] (0:ℝ)) (𝓝 (volume.real (tangential A.e (moving l h i)))) := by
  obtain ⟨x,hx⟩ := A.strict hi
  obtain ⟨P,hP⟩ := NN.original (A.compact hk) hx (A.ht b)
  simpa only [chart_eq,A.linear,zero_smul,add_zero] using
    hP.derivative.continuousWithinAt.tendsto

omit [Fintype ι] in
theorem compact_moving (hk : IsCompact (NI.cell l h)) (i : ι) :
    IsCompact (moving l h i) :=
  hk.inter_right (isClosed_eq (l i).continuous continuous_const)

omit [Fintype ι] in
theorem convex_moving (l : ι → Dual (n+1)) (h : ι → ℝ) (i : ι) :
    Convex ℝ (moving l h i) := by
  intro x hx y hy a b ha hb hab
  refine ⟨NI.convex l h hx.1 hy.1 ha hb hab,?_⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hx.2,hy.2,← add_mul,hab,one_mul]

omit [Fintype ι] in
theorem nonempty_moving (hi : NI.Facet l h i) : (moving l h i).Nonempty := by
  obtain ⟨x,hx,hy⟩ := hi
  refine ⟨x,fun j => ?_,hx⟩
  by_cases he : j=i
  · subst j; exact hx.le
  exact (hy j he).le

end Planar.BDF
