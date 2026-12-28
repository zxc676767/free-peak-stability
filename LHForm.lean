import LHCauchy

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P : Set (Space 2)} {a b c p x y z t s u v : ℝ}

def Q (B A P : Set (Space 2)) := mixed A B*mixed P B-volume.real B*mixed A P

theorem diag (hA : PR.Solid A) : mixed A A=volume.real A := by
  have he := increment (body hA) (body hA) zero_le_one
  rw [one_smul,show A+A=(2:ℝ) • A by
    rw [show (2:ℝ)=1+1 by norm_num,hA.convex.add_smul zero_le_one zero_le_one,one_smul],
    show volume.real ((2:ℝ) • A)=2^2*volume.real A by
      simpa [BL.shell] using BL.shell_vol A (0:Space 2) (by norm_num : (0:ℝ)≤2)] at he
  linarith only [he]

theorem thick (hA : PR.Solid A) (hP : Body P) : PR.Solid (A+P) := by
  obtain ⟨d,hd⟩ := hP.nonempty
  have hs : (fun x => d+x) '' A ⊆ A+P := by
    rintro _ ⟨x,hx,rfl⟩
    change d+x ∈ A+P
    rw [add_comm d x]
    exact Set.add_mem_add hx hd
  have hl := measureReal_mono (μ:=volume) hs ((body hA).add hP).compact.measure_lt_top.ne
  rw [PR.vol_translate] at hl
  exact ⟨hA.compact.add hP.compact,hA.convex.add hP.convex,hA.pos.trans_le hl⟩

theorem projected (hA : PR.Solid A) (hB : PR.Solid B) (hC : PR.Solid C) :
    0 ≤ Q B A A - 2*Q B A C + Q B C C := by
  have hm := cauchy hA hB (body hC)
  have ha := mixed_sq (body hA) (body hB)
  have hc := mixed_sq (body hB) (body hC)
  rw [Q,Q,Q,diag hA,diag hC,symm C B]
  have hp := sq_nonneg (((mixed A B)^2-volume.real A*volume.real B)-
    ((mixed B C)^2-volume.real B*volume.real C))
  nlinarith only [hp,hm,ha,hc]

theorem move (hA : PR.Solid A) (hB : PR.Solid B) (hC : PR.Solid C)
    (hP : Body P) (ht : 0≤t) :
    0 ≤ Q B A A - 2*Q B A C + Q B C C +
      2*t*(Q B A P-Q B C P)+t^2*((mixed P B)^2-volume.real B*volume.real P) := by
  have h := projected (thick hA (hP.smul t)) hB hC
  simp only [Q,diag (thick hA (hP.smul t)),add (body hA) (hP.smul t) (body hB),
    add (body hA) (hP.smul t) (body hC),smul hP (body hB) ht,smul hP (body hC) ht,
    increment (body hA) hP ht,symm P C] at h
  simp only [Q,diag hA]
  linarith only [h]

end Planar.LH
