import BCWFan
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCW
open Dimension ND Ref HG BAP BBF NP
variable {n : ℕ} {s c d y t a z β r u C : ℝ} {K P W A : Set (Space (n+1))}
    {F G : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {l : Dual (n+1)} {b D R : ℕ → ℝ} {Z : ℕ → Space (n+1)}

theorem flat_zone (w : Patch K l) (hz : l w.q=0) :
    w.region ⊆ interior (planarZone w.e K) := by
  rintro _ ⟨y,hy,rfl⟩
  have h : Continuous (fun x => x-w.q) := continuous_id.sub continuous_const
  let U := (fun x => x-w.q) ⁻¹' interior (planarZone w.e (NJ.center K w.q))
  have hu : IsOpen U := isOpen_interior.preimage h
  have hs : U⊆planarZone w.e K := by
    intro x hx
    have hi := interior_subset (show x-w.q ∈ interior (planarZone w.e (NJ.center K w.q)) from hx)
    intro hl
    have hh : (w.e (x-w.q)).1≤0 := by rw [w.he,map_sub,hz,sub_zero,←w.he];exact hl
    have htt : w.q+(x-w.q)∈K := hi hh
    simpa using htt
  apply interior_maximal hs hu
  change w.q+y-w.q ∈ interior (planarZone w.e (NJ.center K w.q))
  rw [add_sub_cancel_left]
  exact w.zone hy

theorem properties (w : Patch K l) :
    IsCompact w.region ∧ Convex ℝ w.region ∧ w.q ∈ w.region := by
  obtain ⟨h₁,h₂,h₃⟩ := window_props w.hF w.hv w.h0 w.ha w.e
  refine ⟨h₁.image (continuous_const.add continuous_id),?_,⟨_,h₃,add_zero w.q⟩⟩
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ a b ha hb h
  refine ⟨_,h₂ hy hz ha hb h,?_⟩
  simp only [smul_add]
  rw [add_add_add_comm,←add_smul,h,one_smul]

theorem scale_zone (hv : Convex ℝ K) (h₀ : 0∈K)
    (ht : t∈Icc (0:ℝ) 1) (hx : x∈planarZone e K) :
    t • x ∈ planarZone e K := by
  intro h
  rcases ht.1.eq_or_lt with h'|h'
  · rwa [←h',zero_smul]
  rw [map_smul,Prod.smul_fst,smul_eq_mul] at h
  have hl : (e x).1≤0 := le_of_not_gt (fun hp => not_lt_of_ge h (mul_pos h' hp))
  exact shrink hv h₀ ht (Set.smul_mem_smul_set (hx hl))

theorem wall (w : Patch K l) (hz : l w.q=0) (x) (hx : x∈K) : (w.e x).1≤0 :=
  (w.he x).trans_le ((w.hsup x hx).trans_eq hz)

theorem at_fan (w : Patch K l) (hz : l w.q=0) (hv : Convex ℝ K) (h₀ : 0∈K)
    (x) (hx : x∈fan w.region) : x∈K ↔ (w.e x).1≤0 := by
  obtain ⟨_,ha,hq⟩ := properties w
  refine ⟨wall w hz x,?_⟩
  obtain ⟨y,hy,t,ht,rfl⟩ := rays ha ⟨_,hq⟩ hx
  exact scale_zone hv h₀ ht (interior_subset (flat_zone w hz hy))

theorem radial (w : Patch K l) (hz : l w.q=0) (hv : Convex ℝ K) (h₀ : 0∈K) :
    Flat (fan w.region) K := by
  intro x hx t ht
  rw [at_fan w hz hv h₀ _ (shrink (fan_convex w.region) (tip _) (Ioc_subset_Icc_self ht)
    (Set.smul_mem_smul_set hx)),at_fan w hz hv h₀ x hx,map_smul,Prod.smul_fst,smul_eq_mul]
  exact ⟨fun h => le_of_not_gt fun h' => not_lt_of_ge h (mul_pos ht.1 h'),
    fun h => mul_nonpos_of_nonneg_of_nonpos ht.1.le h⟩

end Planar.BCW
