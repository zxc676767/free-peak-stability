import OWExterior
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OW
open Dimension ND NP NJ OQ OR OP LU JGTV LK LT JS Ref
variable {n : ℕ} {s u v y l p q t α β : ℝ}
  {f : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {A B C : Set (Space n)}

theorem translate (ha : 0<α) (hb : 0<β)
    (hs : PR.Solid C) (hv : volume.real C=β^n)
    (hi : JS.mix C A α ⊆ B) (w w' z : Space n) :
    ∃ Y, PR.Solid Y ∧ volume.real Y=1 ∧
    ON.segment (move A w z) (β • Y) α ⊆ move B w' z := by
  let Z := α⁻¹ • ((z+w')-(1-α) • (z+w))
  have he : α • Z+(1-α) • (z+w)=z+w' := by
    rw [show α • Z=(z+w')-(1-α) • (z+w) from smul_inv_smul₀ ha.ne' _,sub_add_cancel]
  refine ⟨β⁻¹ • NJ.center C Z,solid_scaled (center_body hs Z) (inv_pos.mpr hb),?_,?_⟩
  · rw [NI.smul_volume _ (inv_pos.mpr hb).le,center_vol,hv,←mul_pow,inv_mul_cancel₀ hb.ne',one_pow]
  rw [smul_inv_smul₀ hb.ne',move,move,center_twice,center_twice]
  rintro _ ⟨_,⟨a,ha',rfl⟩,_,⟨c,hc,rfl⟩,rfl⟩
  change z+w'+((1-α) • a+α • c)∈B
  rw [←he,add_comm ((1-α) • a),add_add_add_comm,←smul_add,←smul_add]
  exact hi (Set.add_mem_add (Set.smul_mem_smul_set hc) (Set.smul_mem_smul_set ha'))
end Planar.OW
