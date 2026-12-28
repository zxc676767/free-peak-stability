import LWGeneral

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LW
open Dimension ND BL HG

variable {n : ℕ} {r x y d a b t C D : ℝ}
  {A B : Set (Space n)} {w : Space n}

theorem undo_unit (ha : PR.Solid A) :
    shell (unit A) 0 (rad A)=A := by
  simp only [unit,shell,image_image,zero_add,smul_inv_smul₀ (rad_pos ha).ne',image_id']

theorem rescale (A B : Set (Space n)) (w : Space n) :
    shell (shell (unit A) w 1) 0 (rad B) =
      shell A (rad B • w) (rad B/rad A) := by
  simp only [shell,unit,image_image,one_smul,zero_add,smul_add,smul_smul,div_eq_mul_inv]

theorem physical_delta (hn : 0<n) (hb : PR.Solid B)
    (A : Set (Space n)) (w : Space n) :
    delta (shell A (rad B • w) (rad B/rad A)) B / volume.real B =
      delta (shell (unit A) w 1) (unit B) := by
  have h := delta_shell (shell (unit A) w 1) (unit B) 0 (rad_pos hb)
  rw [undo_unit hb,rescale,rad_pow B hn] at h
  rw [h,mul_div_cancel_left₀ _ hb.pos.ne']

def err (A B : Set (Space n)) (w : Space n) :=
  delta (shell A w (rad B/rad A)) B / volume.real B

/-- Return to the original coordinates. The same translation, size
adjustment and constant work for the radius and volume deficits. -/
theorem scaled (hn : 0<n) (h : JS.QuantitativeBM n) :
    ∃ K>0, ∀ A B : Set (Space n), PR.Solid A → PR.Solid B →
      ∃ w, ∀ t∈Icc (0:ℝ) 1,
        min (t*rad A) ((1-t)*rad B)*(err A B w)^2 ≤
          K*(rad (JS.mix A B t)-scale A B t) ∧
        (n:ℝ)*(scale A B t)^(n-1)*min (t*rad A) ((1-t)*rad B)*(err A B w)^2 ≤
          K*(volume.real (JS.mix A B t)-(scale A B t)^n) := by
  obtain ⟨K,hK,hq⟩ := unequal hn h
  refine ⟨K,hK,?_⟩
  intro A B ha hb
  obtain ⟨w,hd⟩ := hq A B ha hb
  refine ⟨rad B • w,?_⟩
  intro t ht
  rw [err,physical_delta hn hb]
  refine ⟨hd t ht,?_⟩
  have hp := scale_pos ha hb ht
  have hg := growth hn hp.le (scale_le_rad hn ha hb ht)
  rw [rad_pow _ hn] at hg
  have hl := mul_le_mul_of_nonneg_left (hd t ht)
    (show 0≤(n:ℝ)*(scale A B t)^(n-1) by positivity)
  rw [← mul_assoc,mul_left_comm _ K] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left hg hK.le)

end Planar.LW
