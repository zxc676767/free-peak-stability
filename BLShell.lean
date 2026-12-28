import BPBase
import BLModel
import PRModel

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

variable {K : Set (Space n)} {x y z : Space n} {r t : ℝ}

def shell (K : Set (Space n)) (z : Space n) (r : ℝ) := (fun w => z + r • w) '' K

theorem shell_vol (K : Set (Space n)) (z : Space n) (hr : 0 ≤ r) :
    volume.real (shell K z r) = r^n * volume.real K := by
  have h := (PR.vol_translate (dilate K 0 r) z).trans (area_dilate K 0 hr)
  simpa only [shell,dilate,hom,smul_zero,add_zero,image_image,area] using h

theorem shell_iff (hr : 0 < r) :
    x ∈ shell K z r ↔ r⁻¹ • (x-z) ∈ K := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    rwa [add_sub_cancel_left,inv_smul_smul₀ hr.ne']
  intro hx
  exact ⟨_,hx,by dsimp only; rw [smul_inv_smul₀ hr.ne',add_sub_cancel]⟩

theorem shell_mono (h : PR.Solid K) (h0 : 0 ∈ K) (hr : 0 < r) (ht : r ≤ t) :
    shell K z r ⊆ shell K z t := by
  rintro _ ⟨u,hu,rfl⟩
  have hp := hr.trans_le ht
  rw [shell_iff hp,add_sub_cancel_left,smul_smul,← div_eq_inv_mul]
  simpa only [smul_zero,add_zero] using h.convex hu h0 (div_pos hr hp).le
    (sub_nonneg.mpr ((div_le_one hp).mpr ht)) (by ring)

theorem shell_mix (h : PR.Solid K) (hr : 0 < r) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) (hx : x ∈ shell K z r)
    (hy : y ∈ shell K z t) : a • x + b • y ∈ shell K z (a*r+b*t) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  have hd : 0 < a*r+b*t := by
    rcases ha.eq_or_lt with ha|ha
    · rw [← ha,zero_add] at he
      rw [← ha,he,zero_mul,zero_add,one_mul];exact ht
    exact add_pos_of_pos_of_nonneg (mul_pos ha hr) (mul_nonneg hb ht.le)
  refine ⟨_,h.convex hu hw (div_nonneg (mul_nonneg ha hr.le) hd.le)
    (div_nonneg (mul_nonneg hb ht.le) hd.le) (by rw [← add_div,div_self hd.ne']),?_⟩
  dsimp only
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ hd.ne',
    smul_add,smul_add,add_add_add_comm (a • z),← add_smul,he,one_smul,smul_smul,smul_smul]

end Planar.BL
