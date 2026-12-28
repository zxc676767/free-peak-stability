import BELSample
import BELGeometry
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEL
open Dimension ND NP NJ OP OQ Ref
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
    {s r t y ε : ℝ} {f : Space (m+2) → ℝ}
    {U W : ℕ → Set (Space (m+2))} {Z : ℕ → Space (m+2)}
    {F : ℕ → Space (m+2) → ℝ} {D : ℕ → ℝ}

variable {R : ℕ → ℝ}

theorem actual (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : BEY.Shape s K p) :
    ∃ (U : ℕ → Set (Space (m+2))) (Z : ℕ → Space (m+2)) (F : ℕ → Space (m+2) → ℝ),
      Near K U ∧ Tendsto Z atTop (𝓝 p) ∧ Tendsto F atTop (JS.near (m+2) s) ∧
      Tendsto (fun j => FP.dist s (F j)/Real.sqrt (V.errorV s (F j))) atTop (𝓝 (BDP.C m s)) ∧
      ∀ j, PR.Solid (U j) ∧ Z j∈U j ∧
        ∃ r, Fits s (U j) (Z j) r (1/((j:ℝ)+1)) (F j) := by
  obtain ⟨U,Y,Z,R,hU,hZ,hR,hf⟩ := h
  choose G hG using fun j => fit hs (hf j) (by positivity : 0<1/((j:ℝ)+1))
  refine ⟨U,Z,G,hU,hZ,?_,?_,?_⟩
  · apply tendsto_inf.mpr
    refine ⟨tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩),
      tendsto_principal.mpr (Eventually.of_forall fun j => (hG j).law)⟩
    · exact squeeze_zero (fun j => (hG j).budget.1.le) (fun j => (hG j).budget.2.le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact Eventually.of_forall fun j => (hG j).budget.1
  · have hd := squeeze_zero (fun j => abs_nonneg _) (fun j => (hG j).ratio)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hu := (tendsto_zero_iff_abs_tendsto_zero
      (fun j => FP.dist s (G j)/Real.sqrt (V.errorV s (G j))-R j)).mpr hd
    simpa only [zero_add,sub_add_cancel] using hu.add hR
  intro j
  obtain ⟨_,_,_,_,_,hu,hz,_⟩ := hf j
  exact ⟨hu,hz,_,hG j⟩

theorem scaled_near (hk : PR.Solid K) (hu : ∀ j, PR.Solid (U j)) (ha : Near K U)
    (hz : Tendsto Z atTop (𝓝 p))
    (hf : ∀ j, Fits s (U j) (Z j) (R j) (D j) (F j))
    (hd : Tendsto D atTop (𝓝 0)) (hy : 0≤y) (t : ℝ) :
    Near ((t*T s y) • NJ.center K p) (fun j => t • level (F j) y) := by
  have h₀ (j) : 0∈t • level (F j) 0 := ⟨0,(hf j).summit,smul_zero _⟩
  have hw (j) : t • level (F j) 0⊆closedBall 0 (‖t‖*D j) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall,dist_zero_right,norm_smul]
    exact mul_le_mul_of_nonneg_left
      (by simpa using mem_closedBall.mp ((hf j).tiny hx)) (norm_nonneg _)
  have h' := hd.const_mul ‖t‖
  rw [mul_zero] at h'
  have ht := near hk hu ha hz h₀ hw h' (t*T s y)
  unfold Near at ht ⊢
  refine ht.congr fun j => ?_
  dsimp only
  rw [(hf j).layers y hy]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,Set.add_mem_add (Set.smul_mem_smul_set ha) hb,by dsimp;rw [smul_add,smul_smul]⟩
  rintro ⟨_,⟨_,⟨a,ha,rfl⟩,b,hb,rfl⟩,rfl⟩
  dsimp only
  rw [smul_add,smul_smul]
  exact Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb)

end Planar.BEL
