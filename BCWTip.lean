import BCWAway
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCW
open Dimension ND Ref HG BAP BBF NP
variable {n : ℕ} {s c d y t a z β r u C : ℝ} {K P W A : Set (Space (n+1))}
    {F G : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {l : Dual (n+1)} {b D R : ℕ → ℝ} {Z : ℕ → Space (n+1)}


theorem near (w : Patch K l) (hz : l w.q=0) (hv : Convex ℝ K) (h₀ : 0∈K)
    (hd : ∀ j, 0<D j) (hR : Tendsto R atTop (𝓝 u)) (hu : 0<u)
    (hZ : Tendsto Z atTop (𝓝 x)) (hp : p∈P) (hp' : ∀ x∈P, (w.e x).1≤(w.e p).1) :
    ∃ C>0, ∀ᶠ j in atTop, ∀ v∈fan w.region, v∉(C*D j) • fan w.region →
      (v∈pull K P u (D j) (R j) (Z j) ↔ (w.e v).1≤D j*((w.e p).1-(w.e (Z j)).1)/R j) := by
  obtain ⟨ha,hv',hq⟩ := properties w
  obtain ⟨C,hC,h⟩ := away ha (flat_zone w hz) hd hR hu hZ p
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hR.eventually_const_lt hu] with j hj hr
  intro v hvv hnot
  obtain ⟨y,hy,t,ht,rfl⟩ := rays hv' ⟨_,hq⟩ hvv
  have hc := mul_pos hC (hd j)
  have ht' : C*D j ≤ t := by
    by_contra! hf
    apply hnot
    refine ⟨_,shrink (fan_convex _) (tip _) (show t/(C*D j)∈Icc (0:ℝ) 1 from
      ⟨div_nonneg ht.1 hc.le,(div_le_one hc).mpr hf.le⟩) (Set.smul_mem_smul_set (base _ hy)),?_⟩
    dsimp only
    rw [smul_smul,mul_div_cancel₀ _ hc.ne']
  have hpl := scale_zone hv h₀ ht (hj y hy t ht')
  rw [smul_add,smul_comm t (R j/u),smul_smul t,mul_div_cancel₀ _ (hc.trans_le ht').ne'] at hpl
  exact exact_pull (wall w hz) hp hp' hu (hd j) hr _ hpl

end Planar.BCW
