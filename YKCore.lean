import YKHull
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YK
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β k₀ δ ε M : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F G : Dir n → ℝ} {ω : Dir n} {p : Dual n}

theorem power_mono (ha : PR.Solid A) (hz : 0∈interior A)
    (hb : PR.Solid B) (hw : 0∈interior B) (h : A⊆B) (ω : Dir n) :
    power A ω ≤ power B ω := by
  obtain ⟨hp,hu⟩ := ray ha hz (dir_nz ω)
  have hg := gauge_le_one_of_mem (h hu)
  rw [gauge_smul_of_nonneg hp.le,smul_eq_mul] at hg
  apply pow_le_pow_left₀ hp.le
  simpa only [reach,one_div] using (le_div_iff₀ (gauge_good hb hw (dir_nz ω))).mpr hg

theorem common (ha : PR.Solid A) (hz : 0∈interior A)
    (hb : PR.Solid B) (hw : 0∈interior B) :
    PR.Solid (A∩B) ∧ 0∈interior (A∩B) := by
  have hi : 0∈interior (A∩B) := by rw [interior_inter]; exact ⟨hz,hw⟩
  have hc := ha.compact.inter hb.compact
  refine ⟨⟨hc,ha.convex.inter hb.convex,?_⟩,hi⟩
  exact ENNReal.toReal_pos (ne_of_gt ((isOpen_interior.measure_pos volume ⟨0,hi⟩).trans_le
    (measure_mono interior_subset))) hc.measure_lt_top.ne

theorem power_meet (ha : PR.Solid A) (hz : 0∈interior A)
    (hb : PR.Solid B) (hw : 0∈interior B) (ω : Dir n) :
    power (A∩B) ω = min (power A ω) (power B ω) := by
  obtain ⟨hc,h₀⟩ := common ha hz hb hw
  refine le_antisymm (le_min (power_mono hc h₀ ha hz inter_subset_left ω)
    (power_mono hc h₀ hb hw inter_subset_right ω)) ?_
  have aux (C : Set (Space n)) (hC : PR.Solid C) (h : 0∈interior C)
      (t : ℝ) (ht : 0≤t) (he : t≤radial C ω) : t • ω.1 ∈ C := by
    have hu : gauge C (t • ω.1)≤1 := by
      rw [gauge_smul_of_nonneg ht,smul_eq_mul]
      exact (le_div_iff₀ (gauge_good hC h (dir_nz ω))).mp
        (by rw [one_div];exact he)
    have hx := (gauge_le_one_iff_mem_closure hC.convex
      (mem_interior_iff_mem_nhds.mp h)).mp hu
    rwa [hC.compact.isClosed.closure_eq] at hx
  have ht := le_min (ray ha hz (dir_nz ω)).1.le (ray hb hw (dir_nz ω)).1.le
  have hm : min (radial A ω) (radial B ω) • ω.1 ∈ A∩B :=
    ⟨aux _ ha hz _ ht (min_le_left _ _),aux _ hb hw _ ht (min_le_right _ _)⟩
  have hg := gauge_le_one_of_mem hm
  rw [gauge_smul_of_nonneg ht,smul_eq_mul] at hg
  have he : min (radial A ω) (radial B ω)≤radial (A∩B) ω := by
    simpa only [radial,reach,one_div] using (le_div_iff₀ (gauge_good hc h₀ (dir_nz ω))).mpr hg
  rcases min_choice (radial A ω) (radial B ω) with h|h
  · rw [h] at ht he
    exact (min_le_left _ _).trans (pow_le_pow_left₀ ht he n)
  rw [h] at ht he
  exact (min_le_right _ _).trans (pow_le_pow_left₀ ht he n)

/-- The extra radial volume created by convexification. -/
def excess (A B : Set (Space n)) (δ : ℝ) (ω : Dir n) :=
  (power (upper A B) ω - max (power A ω) (power B ω))/δ

theorem positive (ha : PR.Solid A) (hz : 0∈interior A) (hb : PR.Solid B)
    (hw : 0∈interior B) (hd : 0<δ) (ω : Dir n) : 0≤excess A B δ ω := by
  have hu := solid ha hb
  have hi := interior_mono (left A B) hz
  exact div_nonneg (sub_nonneg.mpr (max_le (power_mono ha hz hu hi (left _ _) ω)
    (power_mono hb hw hu hi (right _ _) ω))) hd.le

/-- It suffices to test the supporting covector at the first endpoint.
No control of normals selected on the new faces of the hull is needed. -/
theorem compare (ha : PR.Solid A) (hz : 0∈interior A) (hb : PR.Solid B)
    (hd : 0<δ) (he : 0<ε) (hc : Controlled A (upper A B) K M ε)
    (ht : Touch A ω.1 (nu A 0 ω)) (F : Dir n → ℝ) :
    excess A B δ ω ≤ |(power A ω-power B ω)/δ-(n:ℝ)*power K ω*F ω| +
      (ε*(1+|F ω|)^2+M^2/ε*OQ.loss 2 A B A 0 δ F ω) := by
  have hs := support_lower ha hz (solid ha hb) (interior_mono (left A B) hz) ht hd
  rw [sup_upper ha hb] at hs
  unfold excess
  rcases le_total (supVal B (nu A 0 ω)) (supVal A (nu A 0 ω)) with h|h
  · rw [max_eq_left h,sub_self,zero_div,mul_zero] at hs
    have h₀ : 0≤OQ.loss 2 A B A 0 δ F ω := sq_nonneg _
    have hu := (le_div_iff₀ hd).mp hs
    rw [zero_mul] at hu
    exact le_trans (b:=0) (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((sub_nonneg.mp hu).trans (le_max_left _ _))) hd.le) (by positivity)
  rw [max_eq_right h] at hs
  have hu := QA.scalar (t:=F ω) he (hc ω).1 (hc ω).2 hs
  have hv := le_abs_self ((power A ω-power B ω)/δ-(n:ℝ)*power K ω*F ω)
  have hh := div_le_div_of_nonneg_right (sub_le_sub_left
    (le_max_right (power A ω) (power B ω)) (power (upper A B) ω)) hd.le
  refine hh.trans ?_
  rw [OQ.loss,show (power (upper A B) ω-power B ω)/δ =
    (power A ω-power B ω)/δ-(power A ω-power (upper A B) ω)/δ by rw [←sub_div];ring_nf]
  linarith only [hu,hv]

end Planar.YK
