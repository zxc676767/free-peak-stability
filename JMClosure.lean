import JPCert
import PRSolid

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JM
open QP
variable {n : ℕ} {ν : Measure (Vec n)} {p : Vec n → ℝ} {x y : Vec n} {t u : ℝ}

def S (p : Vec n → ℝ) := {x | 0 < p x}
def hyp (p : Vec n → ℝ) :=
  closure {z : Vec n × ℝ | z.1 ∈ S p ∧ z.2 ≤ Real.log (p z.1)}
def fiber (p : Vec n → ℝ) (x : Vec n) := {t | (x,t) ∈ hyp p}

theorem cv (h : Density ν p) : Convex ℝ (hyp p) :=
  h.shape.convex_hypograph.closure

theorem cover (hx : x ∈ S p) : Real.log (p x) ∈ fiber p x :=
  subset_closure (show (x,Real.log (p x)) ∈
    {z : Vec n × ℝ | z.1 ∈ S p ∧ z.2 ≤ Real.log (p z.1)} from ⟨hx,le_rfl⟩)

theorem projected (ht : t ∈ fiber p x) : x ∈ closure (S p) := by
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_seq_limit.mp (show (x,t) ∈ hyp p from ht)
  rw [nhds_prod_eq] at hw'
  exact mem_closure_iff_seq_limit.mpr ⟨fun n => (w n).1,fun n => (hw n).1,hw'.fst⟩

theorem downward (ht : t ∈ fiber p x) (hu : u ≤ t) : u ∈ fiber p x := by
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_seq_limit.mp (show (x,t) ∈ hyp p from ht)
  rw [nhds_prod_eq] at hw'
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun i => ((w i).1, (w i).2 - t + u),fun i => ⟨(hw i).1,?_⟩,?_⟩
  · change (w i).2 - t + u ≤ Real.log (p (w i).1)
    linarith only [hu,(hw i).2]
  have he : Tendsto (fun i => (w i).2-t+u) atTop (𝓝 u) := by
    simpa using ((hw'.snd.sub_const t).add_const u)
  exact hw'.fst.prodMk_nhds he

theorem inside (h : Density ν p) (hx : x ∈ interior (S p)) (ht : t ∈ fiber p x) :
    t ≤ Real.log (p x) := by
  have hc : ContinuousAt (fun y => Real.log (p y)) x :=
    h.shape.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_seq_limit.mp (show (x,t) ∈ hyp p from ht)
  rw [nhds_prod_eq] at hw'
  exact le_of_tendsto_of_tendsto hw'.snd (hc.tendsto.comp hw'.fst)
    (Eventually.of_forall fun i => (hw i).2)

theorem has_interior [IsProbabilityMeasure ν] (h : Density ν p) :
    (interior (S p)).Nonempty := by
  have he : ∀ᵐ x ∂volume, x ∉ frontier (S p) := by
    simp only [ae_iff,not_not,setOf_mem_eq]
    exact h.shape.1.addHaar_frontier volume
  obtain ⟨x,hx,hh⟩ := (h.pos.and (he.filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr h.ac))).exists
  exact ⟨x,by by_contra hn;exact hh ⟨subset_closure hx,hn⟩⟩

theorem bounded [IsProbabilityMeasure ν] (h : Density ν p) (x : Vec n) :
    BddAbove (fiber p x) := by
  obtain ⟨y,hy⟩ := has_interior h
  let m := (1/2:ℝ) • y + (1/2:ℝ) • x
  refine ⟨2*Real.log (p m)-Real.log (p y),fun t ht => ?_⟩
  have hm : m ∈ interior (S p) := h.shape.1.combo_interior_closure_mem_interior
    hy (projected ht) (by norm_num) (by norm_num) (by norm_num)
  have hc : (1/2:ℝ)*Real.log (p y)+(1/2:ℝ)*t ∈ fiber p m :=
    cv h (show (y,Real.log (p y)) ∈ hyp p from cover (interior_subset hy))
      (show (x,t) ∈ hyp p from ht) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  linarith only [inside h hm hc]

end Planar.JM
