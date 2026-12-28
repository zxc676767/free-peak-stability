import TLGauge

/-! A pure clipped power profile determines a truncated gauge
pointwise. At cutoff zero every positive level is the same body. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TL
open BP ND Dimension BL
variable {n : ℕ} {s a b t y m θ : ℝ} {f : Space n → ℝ}
variable {K : Set (Space n)} {z x : Space n}

theorem shape_model (hf : Law s f) (ha : a ∈ insert 0 (interval s))
    (hp : ProfileOf f (shape s a)) : PR.Model (level f) (Ioi 0) (shape s a) := by
  rcases ha with rfl|ha
  · rw [shape,if_pos rfl] at hp ⊢
    obtain ⟨z,hz⟩ := hf.attained
    have hk : PR.Solid (level f 1) := ⟨hf.level_compact _,hf.level_convex _,hf.vol_pos one_pos⟩
    apply PR.model_of_dilates hk (mode_level hz hf zero_le_one) one_pos
    intro t ht
    change 0 < t at ht
    have he : volume.real (level f t) = volume.real (level f 1) :=
      mul_left_cancel₀ hf.M_eq.1.ne' ((hp t ht).trans (hp 1 one_pos).symm)
    rw [div_one,PR.dilate_one]
    rcases le_total t 1 with h|h
    · exact (hf.level_eq one_pos (hf.level_compact t) (PR.nested hf h) he.ge).symm
    exact hf.level_eq ht (hf.level_compact 1) (PR.nested hf h) he.le
  rw [shape,if_neg ha.1.ne'] at hp ⊢
  exact low_model hf ha.1 ha.2 hp

theorem shape_geometry (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ha : a ∈ insert 0 (interval s)) :
    ProfileOf f (shape s a) ↔ ∃ (K : Set (Space n)) (z : Space n),
      PR.Solid K ∧ 0 ∈ K ∧ M f * volume.real K * moment n (shape s a) 0 = 1 ∧
      f = truncated s (M f) a K z := by
  constructor
  · intro hp
    have hg := shape_model hf ha hp
    have hv := (model_volume hf (shape_arc ha) hg).2
    obtain ⟨z,K,h,h0,he⟩ := hg
    refine ⟨K,z,h,h0,hv K z h he,BL.level_ext hf.M_eq.1 (fun x => ⟨hf.nonneg x,hf.M_eq.2 x⟩)
      (truncated_bounds hf.M_eq.1 s a K z) ?_⟩
    intro t ht x
    rw [truncated_level hf.M_eq.1 h h0 ha ht]
    change x ∈ level f t ↔ _
    rw [he t ht]
    rfl
  rintro ⟨K,z,h,h0,hv,he⟩
  exact he.symm ▸ (truncated_law hn hs hf.M_eq.1 h h0 ha hv z).2.2

end Planar.TL
