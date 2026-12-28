import BCTResult

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCJ
open BCT BCL YH ICZ
variable {n : ℕ} {s c d : ℝ}
variable {ι : Type*} [Fintype ι] {m : ι → ℝ}

/-- The derivative on the negative-residual branch uses the reduced
quantile precisely on the marked facets. -/
def negSlope (n : ℕ) (s c u : ℝ) := (if u=0 then aStar n s c else a n s c)-q n s

/-- Explicit derivative of the game at a fixed residual vector. -/
def slope (n : ℕ) (s : ℝ) (k m : ι → ℝ) (c : ℝ) (y : ι → ℝ) :=
  cost (q (n+1) s-a (n+1) s (-c)) (fun i => negSlope (n+1) s c (k i)) m y

theorem coeff_cont (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    ContinuousAt (fun t => q n s-a n s (-t)) c ∧
    ∀ u, ContinuousAt (fun t => negSlope n s t u) c := by
  refine ⟨continuousAt_const.sub ((a_contAt hs (YJ.flip hc)).comp continuousAt_id.neg),?_⟩
  intro u
  by_cases hu : u=0
  · simp only [negSlope,if_pos hu]
    exact ((IDE.star_cont hn hs).continuousAt (isOpen_Ioo.mem_nhds hc)).sub continuousAt_const
  simp only [negSlope,if_neg hu]
  exact (a_contAt hs hc).sub continuousAt_const

theorem joint (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (k m : ι → ℝ) :
    ContinuousOn (Function.uncurry (slope n s k m)) (Ioo (-1:ℝ) 1 ×ˢ univ) := by
  let D := Ioo (-1:ℝ) 1 ×ˢ (univ : Set (ι → ℝ))
  have hp : ContinuousOn (fun x : ℝ × (ι → ℝ) => q (n+1) s-a (n+1) s (-x.1)) D :=
    fun _ hx => (((coeff_cont hn hs hx.1).1).comp continuousAt_fst).continuousWithinAt
  have hq (i) : ContinuousOn (fun x : ℝ × (ι → ℝ) => negSlope (n+1) s x.1 (k i)) D :=
    fun _ hx => (((coeff_cont hn hs hx.1).2 (k i)).comp continuousAt_fst).continuousWithinAt
  change ContinuousOn (fun x : ℝ × (ι → ℝ) => ∑ i,
    m i*charge (q (n+1) s-a (n+1) s (-x.1)) (negSlope (n+1) s x.1 (k i)) (x.2 i)) D
  apply continuousOn_finset_sum
  intro i _
  have he : Continuous (fun x : ℝ × (ι → ℝ) => x.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact continuousOn_const.mul (((he.max continuous_const).continuousOn.mul hp).add
    ((he.neg.max continuous_const).continuousOn.mul (hq i)))

theorem cont (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (k m : ι → ℝ)
    (hc : c∈Ioo (-1:ℝ) 1) :
    ContinuousAt (fun t => slope n s k m t) c := by
  apply continuousAt_pi.mpr
  intro y
  have hu : ContinuousAt (Function.uncurry (slope n s k m)) (c,y) :=
    (joint hn hs k m).continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hc,mem_univ y⟩)
  have hv : ContinuousAt (fun t : ℝ => (t,y)) c :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact hu.comp (f:=fun t => (t,y)) hv

end Planar.BCJ
