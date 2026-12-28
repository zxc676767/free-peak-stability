import BEJApprox
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEJ
open Dimension ND NI NP NJ OP
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
  {s I E r ε : ℝ} {F : Dir (m+2) → ℝ}

/-- Finite optimization models with both bodies polytopal. -/
def Sample (s : ℝ) (X Y : Set (Space (m+2))) (z : Space (m+2)) (r : ℝ) : Prop :=
  BEY.Sample s X Y z r ∧ ON.Polytope X ∧ ON.Polytope Y

/-- The motion of the test body leaves all prices unchanged. Only the energy denominator has to pass to the limit. -/
theorem fixed {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {h b : ι → ℝ}
    (hx : PR.Solid X) (hz : z∈X) (hy : PR.Solid Y)
    (hf : BCW.Facets (NJ.center X z) l h b) (he : 0<OQ.Q X X Y) (s : ℝ) :
    ∃ (P : ℕ → Set (Space (m+2))) (u : ℕ → ℝ),
      OQ.Near Y P ∧
      Tendsto u atTop (𝓝 (BCQ.value (BCL.bill s l h (fun i => supVal Y (l i)) b)/
        (2*volume.real X)/Real.sqrt (OQ.Q X X Y))) ∧
      ∀ᶠ j in atTop, Sample s X (P j) z (u j) ∧ Y⊆P j ∧
        (∀ i, supVal (P j) (l i) = supVal Y (l i)) ∧
        BCL.bill s l h (fun i => supVal (P j) (l i)) b =
          BCL.bill s l h (fun i => supVal Y (l i)) b := by
  obtain ⟨P,hP,hj⟩ := sequence hy l
  have hQ := OQ.continuous_Q hx hx hy (fun _ => hx) (fun _ => hx) (fun j => (hj j).1)
    (OQ.constant_near X) (OQ.constant_near X) hP
  let V := BCQ.value (BCL.bill s l h (fun i => supVal Y (l i)) b)/(2*volume.real X)
  refine ⟨P,fun j => V/Real.sqrt (OQ.Q X X (P j)),hP,
    tendsto_const_nhds.div hQ.sqrt (Real.sqrt_pos.mpr he).ne',?_⟩
  filter_upwards [hQ.eventually_const_lt he] with j hj'
  obtain ⟨hp,hpoly,hs,hl⟩ := hj j
  have hb : BCL.bill s l h (fun i => supVal (P j) (l i)) b =
      BCL.bill s l h (fun i => supVal Y (l i)) b := by rw [funext hl]
  have hs' : BEY.Sample s X (P j) z (V/Real.sqrt (OQ.Q X X (P j))) :=
    ⟨ι,inferInstance,l,h,b,hx,hz,hp,hf,hj',by rw [hb]⟩
  exact ⟨⟨hs',hs'.poly,hpoly⟩,hs,hl,hb⟩

theorem close (h : BEY.Sample s X Y z r) (he : 0<ε) :
    ∃ W r', Sample s X W z r' ∧ Y⊆W ∧ hausdorffDist Y W<ε ∧ dist r' r<ε := by
  obtain ⟨ι,hι,l,w,b,hx,hz,hy,hf,hQ,rfl⟩ := h
  obtain ⟨P,u,hP,hu,hh⟩ := fixed hx hz hy hf hQ s
  obtain ⟨j,hj,hd,hr⟩ := (hh.and ((Tendsto.eventually_lt_const he hP).and
    (Metric.tendsto_nhds.mp hu ε he))).exists
  exact ⟨P j,u j,hj.1,hj.2.1,hd,hr⟩

end Planar.BEJ
