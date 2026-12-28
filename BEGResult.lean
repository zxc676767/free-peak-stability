import BEGSolve
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEG
open Dimension NP NJ NI
variable {n : ℕ} {ι : Type} {L : ι → Dual (n+1)}
    {A B : Set (Space (n+1))} {h w : ι → ℝ} {i : ι} {t : ℝ}

variable {m μ α : ι → ℝ} {τ : ℝ}

theorem area_off (F : NN.Frame (L i)) (h : ι → ℝ) (x : Space (n+1)) :
    F.area (off L h x)=F.area h := by
  have he : F.ht (off L h x)=off F.rows (F.ht h) (F.e x).2 := by
    funext j
    exact (F.slack h j x).symm
  rw [NN.Frame.area,he,off_cell,PR.vol_translate]
  rfl

theorem translate (hf : BCW.Facets A L h m) (x : Space (n+1)) :
    BCW.Facets ((fun y => -x+y) '' A) L (off L h x) m := by
  obtain ⟨rfl,_⟩ := BDW.geometry hf
  obtain ⟨_,q,p,E,z,hp,hq,hq',hz,hj,he,hm⟩ := hf
  let F : ∀ i, NN.Frame (L i) := fun i => ⟨E i,he i,z i,hz i,hj i⟩
  rw [←off_cell]
  apply of_areas (q:=p-x) _ _ F
  · intro i
    rw [area_off,hm,NN.Frame.area,←BDF.chart_eq]
    rfl
  · intro i
    rw [map_sub]
    unfold off; linarith only [hp i]
  · intro i
    refine ⟨q i-x,by rw [map_sub,hq];rfl,?_⟩
    intro j hj
    rw [map_sub]
    unfold off; linarith only [hq' i j hj]

variable [Fintype ι]

theorem solve_zero (hn : 0<n) (hk : PR.Solid A) (hf : BCW.Facets A L h m)
    (hp : ∀ i, 0<μ i) (hb : ∀ x, ∑ i, μ i*L i x=0) :
    ∃ B w, PR.Solid B ∧ 0∈interior B ∧ BCW.Facets B L w μ := by
  obtain ⟨B,w,hB,hf'⟩ := solve hn hk hf hp hb
  obtain ⟨p,hp'⟩ := hB.interior_nonempty
  refine ⟨_,_,hB.translate (-p),?_,translate hf' p⟩
  rw [mem_interior_iff_mem_nhds] at hp' ⊢
  have ht : Tendsto (fun y => p+y) (𝓝 0) (𝓝 p) := by
    simpa only [add_zero] using (show Continuous (fun y => p+y) by fun_prop).tendsto 0
  exact mem_of_superset (ht hp') fun x hx => ⟨p+x,hx,neg_add_cancel_left p x⟩

/-- Exact discrete perturbation of surface area with the origin interior.
Only the translation balance is needed here. -/
theorem marked (hn : 0<n) (hk : PR.Solid A) (hf : BCW.Facets A L h m)
    (hp : ∀ i, 0<1-τ*α i) (hb : ∀ x, ∑ i, m i*α i*L i x=0) :
    ∃ B w, PR.Solid B ∧ 0∈interior B ∧ BCW.Facets B L w (fun i => (1-τ*α i)*m i) := by
  apply solve_zero hn hk hf (fun i => mul_pos (hp i) (BCU.positive hk.compact hf i))
  intro x
  have he (i) : (1-τ*α i)*m i*L i x=m i*L i x-τ*(m i*α i*L i x) := by ring
  simp only [he,Finset.sum_sub_distrib,←Finset.mul_sum,hb,balance hk hf,mul_zero,sub_zero]

end Planar.BEG
