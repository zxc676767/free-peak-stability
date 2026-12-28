import BEGScale
import BDKResult
import BDWFirst
import BCUResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEG
open Dimension NP NJ NI
variable {n : ℕ} {ι : Type} {L : ι → Dual (n+1)}
    {A B : Set (Space (n+1))} {h w : ι → ℝ} {i : ι} {t : ℝ}

variable [Fintype ι] {m μ : ι → ℝ}

omit [Fintype ι] in
theorem of_areas {q : Space (n+1)} (ha : ∀ i, L i q<h i)
    (hf : ∀ i, Facet L h i) (F : ∀ i, NN.Frame (L i))
    (he : ∀ i, (F i).area h=μ i) :
    BCW.Facets (cell L h) L h μ := by
  choose v hv hv' using hf
  refine ⟨fun _ => Iff.rfl,v,q,fun i => (F i).e,fun i => (F i).jac,ha,hv,hv',
    fun i => (F i).pos,fun i => (F i).scale,fun i => (F i).eq,?_⟩
  intro i
  rw [←he,NN.Frame.area,←BDF.chart_eq]
  rfl

/-- A discrete Minkowski solution with exactly the prescribed masses.
The normalization of the defining linear forms is arbitrary. -/
theorem solve (hn : 0<n) (hk : PR.Solid A) (hf : BCW.Facets A L h m)
    (hp : ∀ i, 0<μ i) (hb : ∀ x, ∑ i, μ i*L i x=0) :
    ∃ B w, PR.Solid B ∧ BCW.Facets B L w μ := by
  obtain ⟨rfl,⟨p,hp'⟩,hi⟩ := BDW.geometry hf
  obtain ⟨F⟩ := NN.frames hp' hi
  obtain ⟨b,q,hc,hq,hv,hd,hb',hs,_⟩ := BDK.solve hk hi hp hb
  let D := (∑ j, μ j*b j)/((n+1:ℕ):ℝ)
  have hD : 0<D := div_pos hd (by positivity)
  let r := D^(1/(n:ℝ))
  have hr : 0<r := Real.rpow_pos_of_pos hD _
  have hr' : r^n=D := by
    unfold r
    rw [←Real.rpow_mul_natCast hD.le,one_div_mul_cancel (show (n:ℝ)≠0 by positivity),
      Real.rpow_one]
  refine ⟨cell L (r • b),r • b,⟨compact_any hc hq _,NI.convex _ _,?_⟩,
    of_areas (q:=r • q) ?_ ?_ F ?_⟩
  · rw [cell_smul _ _ hr,smul_volume _ hr.le,hv,mul_one]
    exact pow_pos hr _
  · intro i
    rw [map_smul]
    exact mul_lt_mul_of_pos_left (hq i) hr
  · intro i
    obtain ⟨z,hz,hz'⟩ := hb' i
    refine ⟨r • z,by rw [map_smul,hz];rfl,?_⟩
    intro j hj
    rw [map_smul]
    exact mul_lt_mul_of_pos_left (hz' j hj) hr
  intro i
  rw [area_smul hr,hr']
  unfold D
  rw [div_mul_eq_mul_div,hs i (F i)]

/-- Translation invariance supplies the balance condition on a facet system. -/
theorem balance (hk : PR.Solid A) (hf : BCW.Facets A L h m) (x : Space (n+1)) :
    ∑ i, m i*L i x=0 := by
  have ht := BDW.first hk.compact hf (fun i => L i x)
  apply tendsto_nhds_unique ht
  obtain ⟨rfl,_⟩ := BDW.geometry hf
  refine tendsto_const_nhds.congr fun t => ?_
  have he : h+t • (fun i => L i x)=off L h (-(t • x)) := by
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,off,map_neg,map_smul,sub_neg_eq_add]
  rw [BDW.body,he,off_cell,PR.vol_translate,sub_self,zero_div]

end Planar.BEG
