import KLBody
import KLWidth

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KL
open KG
variable {A B : Set E} {Y : E →ₗ[ℝ] ℝ} {x y z a b p q t : ℝ} {X : ℝ → E}

variable {U V W : Trace} {C : Set E}

theorem sample_limit (hA : Body A) (hU : Selects A U) :
    Tendsto (sample U) atTop (𝓝 (volume.real A)) := by
  obtain ⟨P⟩ := face_exists hA.compact hA.convex hA.nonempty up
  obtain ⟨Q⟩ := face_exists hA.compact hA.convex hA.nonempty down
  rw [← area_pair P Q]
  exact (area_limit P hU.1).add (area_limit Q hU.2)

/-- Minkowski's planar area polynomial, valid also for segments and points. -/
theorem polynomial (hA : Body A) (hB : Body B) (ha : 0≤a) (hb : 0≤b) :
    volume.real (a • A+b • B) = a^2*volume.real A+b^2*volume.real B+
      a*b*(volume.real (A+B)-volume.real A-volume.real B) := by
  obtain ⟨U,hU⟩ := hA.selects
  obtain ⟨V,hV⟩ := hB.selects
  have ht := sample_limit ((hA.smul a).add (hB.smul b)) ((hU.smul ha).add (hV.smul hb))
  have h₁ := sample_limit hA hU
  have h₂ := sample_limit hB hV
  have h₃ := sample_limit (hA.add hB) (hU.add hV)
  have hl := ((h₁.const_mul (a^2)).add (h₂.const_mul (b^2))).add
    (((h₃.sub h₁).sub h₂).const_mul (a*b))
  exact tendsto_nhds_unique ht (hl.congr' (Eventually.of_forall (fun n => (sample_quad U V a b n).symm)))

/-- The planar three-set identity. -/
theorem triple (hA : Body A) (hB : Body B) (hC : Body C) :
    volume.real (A+B+C)+volume.real A+volume.real B+volume.real C =
      volume.real (A+B)+volume.real (A+C)+volume.real (B+C) := by
  obtain ⟨U,hU⟩ := hA.selects
  obtain ⟨V,hV⟩ := hB.selects
  obtain ⟨W,hW⟩ := hC.selects
  have h₁ := sample_limit ((hA.add hB).add hC) ((hU.add hV).add hW)
  have h₂ := sample_limit (hA.add hB) (hU.add hV)
  have h₃ := sample_limit (hA.add hC) (hU.add hW)
  have h₄ := sample_limit (hB.add hC) (hV.add hW)
  have hl := ((h₁.add (sample_limit hA hU)).add (sample_limit hB hV)).add (sample_limit hC hW)
  exact tendsto_nhds_unique hl (((h₂.add h₃).add h₄).congr'
    (Eventually.of_forall (fun n => (sample_triple U V W n).symm)))

def mixed (A B : Set E) := (volume.real (A+B)-volume.real A-volume.real B)/2

theorem mixed_symm (A B : Set E) : mixed A B=mixed B A := by
  rw [mixed,mixed,add_comm A B]
  ring

theorem mixed_add (hA : Body A) (hB : Body B) (hC : Body C) :
    mixed (A+B) C=mixed A C+mixed B C := by
  unfold mixed
  linarith only [triple hA hB hC]

theorem mixed_smul (hA : Body A) (hB : Body B) (ha : 0≤a) :
    mixed (a • A) B=a*mixed A B := by
  have he := polynomial hA hB ha (le_refl 0)
  have hj := polynomial hA hB ha zero_le_one
  have hz : (0:ℝ) • B = (0:Set E) := by
    ext x
    constructor
    · rintro ⟨b,_,rfl⟩
      simp
    intro h
    obtain ⟨b,hb⟩ := hB.nonempty
    exact ⟨b,hb,by simpa using (show x=(0:E) from h).symm⟩
  rw [hz,add_zero] at he
  rw [one_smul] at hj
  unfold mixed
  linarith only [he,hj]

theorem variation (hA : Body A) (hB : Body B) :
    HasDerivWithinAt (fun t : ℝ => volume.real (A+t • B)) (2*mixed A B) (Ici 0) 0 := by
  have h := (((hasDerivAt_const (0:ℝ) (volume.real A)).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (volume.real B))).add
    ((hasDerivAt_id' (0:ℝ)).mul_const (2*mixed A B)))
  simp only [Nat.cast_ofNat,mul_one,pow_one,mul_zero,zero_mul,add_zero,one_mul,zero_add] at h
  norm_num at h
  refine h.hasDerivWithinAt.congr ?_ ?_
  · intro t ht
    have he := polynomial hA hB zero_le_one (show 0≤t from ht)
    rw [one_smul] at he
    rw [he,mixed]
    ring
  have he := polynomial hA hB zero_le_one (le_refl 0)
  rw [one_smul] at he
  rw [he]
  ring

end Planar.KL
