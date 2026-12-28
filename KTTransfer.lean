import KTDilation

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KT
open Dimension ND BP Ref CX
variable {n : ℕ} {s u v a b l r x y d c t k L δ : ℝ}
  {A B C : Set (Space n)} {f : Space n → ℝ}


open BL HG

theorem small_euclidean (h : Small) {A B : Set (Space 2)}
    (hA : PR.Solid A) (hB : PR.Solid B)
    (ha : volume.real A=1) (hb : volume.real B=1)
    (hd : 0<δ) (ht : δ≤1/16) (hm : volume.real (JS.mix A B (1/2)) ≤ 1+δ) :
    ∃ (z : Space 2) (d : ℝ), 0<d ∧ |d^2-1| ≤ 100*Real.sqrt δ ∧
      volume.real (A \ shell B z d) ≤ 5000*Real.sqrt δ := by
  obtain ⟨e,he⟩ := coordinates (E:=ℝ×ℝ) (F:=Space 2)
    (by simp [Space,Module.finrank_prod]) (by simp [Space])
  have hv (S : Set (Space 2)) (hS : MeasurableSet S) : volume.real (e ⁻¹' S) = volume.real S :=
    congrArg ENNReal.toReal (he.measure_preimage hS.nullMeasurableSet)
  have hc : IsCompact (JS.mix A B (1/2)) := (hA.compact.smul _).add (hB.compact.smul _)
  have hh : (1/2:ℝ) • (e ⁻¹' A) + (1-1/2:ℝ) • (e ⁻¹' B) ⊆ e ⁻¹' JS.mix A B (1/2) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    change e ((1/2:ℝ) • x + (1-1/2:ℝ) • y) ∈ JS.mix A B (1/2)
    rw [map_add,map_smul,map_smul]
    exact Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy)
  have hm' := (measureReal_mono (μ:=volume) hh
    (e.toHomeomorph.isCompact_preimage.mpr hc).measure_lt_top.ne).trans
    ((hv _ hc.measurableSet).trans_le hm)
  obtain ⟨z,d,hd',ht',hz⟩ := h (e ⁻¹' A) (e ⁻¹' B)
    (e.toHomeomorph.isCompact_preimage.mpr hA.compact)
    (e.toHomeomorph.isCompact_preimage.mpr hB.compact)
    (hA.convex.linear_preimage e.toLinearEquiv.toLinearMap)
    (hB.convex.linear_preimage e.toLinearEquiv.toLinearMap)
    ((hv _ hA.compact.measurableSet).trans ha)
    ((hv _ hB.compact.measurableSet).trans hb) δ hd ht hm'
  have heq : e ⁻¹' shell B (e z) d = (fun p => z + d • p) '' (e ⁻¹' B) := by
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      refine ⟨e.symm y,by simpa only [mem_preimage,e.apply_symm_apply],?_⟩
      apply e.injective
      rw [map_add,map_smul,e.apply_symm_apply]
      exact hxy
    rintro ⟨y,hy,rfl⟩
    exact ⟨e y,hy,by simp⟩
  refine ⟨e z,d,hd',ht',?_⟩
  rw [← hv _ (hA.compact.measurableSet.diff (shell_compact hB (e z) d).measurableSet),
    show e ⁻¹' (A \ shell B (e z) d) = (e ⁻¹' A) \ (e ⁻¹' shell B (e z) d) by rfl,heq]
  exact hz

/-- Transfer one-sided overlap stability to equal-volume quantitative Brunn–Minkowski.
The cases of zero excess and of large excess require no planar inequality. -/
theorem transfer (h : Small) : JS.QuantitativeBM 2 := by
  refine ⟨10200,by norm_num,?_⟩
  intro A B hA hB ha hb
  let δ := volume.real (JS.mix A B (1/2))-1
  rcases le_or_gt δ 0 with hd|hd
  · obtain ⟨w,hw⟩ := eq_midpoint (by norm_num) hA hB ha hb (sub_nonpos.mp hd)
    exact ⟨w,hw.trans_le (by positivity)⟩
  rcases le_total (1/16) δ with ht|ht
  · exact large hA hB ha hb ht
  obtain ⟨z,d,hd',ht',hz⟩ := small_euclidean h hA hB ha hb hd ht (by dsimp [δ];linarith)
  obtain ⟨w,hw⟩ := remove_dilation hA hB ha hb z hd'
  refine ⟨w,hw.trans ?_⟩
  change _ ≤ 10200*Real.sqrt δ
  linarith only [ht',hz]

end Planar.KT
