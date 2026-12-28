import BELShift
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEL
open Dimension ND NP NJ OP OQ Ref
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
    {s r t y ε : ℝ} {f : Space (m+2) → ℝ}
    {U W : ℕ → Set (Space (m+2))} {Z : ℕ → Space (m+2)}
    {F : ℕ → Space (m+2) → ℝ} {D : ℕ → ℝ}

abbrev ident (n : ℕ) := ContinuousLinearEquiv.refl ℝ (Space n)

theorem unit_eq (hf : PR.Solid (level f y)) :
    LK.unitLevel f y=OR.unitBody (level f y) := by
  have hp := OR.vol_pos hf
  ext x
  constructor
  · intro hx
    exact ⟨_,hx,inv_smul_smul₀ hp.ne' x⟩
  rintro ⟨u,hu,rfl⟩
  change OR.volRadius (level f y) • (OR.volRadius (level f y))⁻¹ • u ∈ level f y
  rwa [smul_inv_smul₀ hp.ne']

theorem unit_scale (ht : 0<t) (X : Set (Space (m+2))) :
    OR.unitBody (t • X)=OR.unitBody X := by
  rw [OR.unitBody,OR.multiplier,OR.vol_scale X ht,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]
  rfl

theorem normalized (hk : PR.Solid K) (hK : volume.real K=1)
    (hf : ∀ j, PR.Solid (level (F j) y)) (ht : 0<t)
    (h : Near (NJ.center K p) (fun j => t • level (F j) y)) :
    Near K (fun j => LU.normalized (F j) y (ident (m+2)) p) := by
  have hn := OR.unit_near (center_body hk p) (fun j => solid_scaled (hf j) ht) h
    ((center_vol K p).trans hK)
  have he : (fun x => p+x) '' NJ.center K p=K :=
    image_preimage_eq _ (fun y => ⟨-p+y,add_neg_cancel_left _ _⟩)
  unfold Near at hn ⊢
  refine hn.congr fun j => ?_
  dsimp only
  rw [unit_scale ht,LU.normalized,unit_eq (hf j)]
  change hausdorffDist (NJ.center K p) _=hausdorffDist K
    ((fun x => p+x) '' OR.unitBody (level (F j) y))
  exact (hausdorffDist_image (isometry_add_left p)
    (s:=NJ.center K p) (t:=OR.unitBody (level (F j) y))).symm.trans (by rw [he])

end Planar.BEL
