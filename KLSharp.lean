import KLEuclidean
import JSMix

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KL
open KG
variable {A B : Set E} {Y : E →ₗ[ℝ] ℝ} {x y z a b p q t : ℝ} {X : ℝ → E}

namespace Plane
open Dimension ND
variable {S T : Set V}

theorem chord (hS : PR.Solid S) (hT : PR.Solid T)
    (ha : volume.real S=1) (hb : volume.real T=1) (ht : t∈Icc (0:ℝ) 1) :
    volume.real (JS.mix S T t)-1=2*t*(1-t)*(mixed S T-1) := by
  rw [JS.mix,polynomial hS hT ht.1 (sub_nonneg.mpr ht.2),ha,hb]
  ring

theorem midpoint (hS : PR.Solid S) (hT : PR.Solid T)
    (ha : volume.real S=1) (hb : volume.real T=1) :
    mixed S T-1=2*(volume.real (JS.mix S T (1/2))-1) := by
  rw [chord hS hT ha hb (by constructor <;> norm_num)]
  ring

theorem mixed_ge (hS : PR.Solid S) (hT : PR.Solid T)
    (ha : volume.real S=1) (hb : volume.real T=1) :
    1 ≤ mixed S T := by
  linarith only [midpoint hS hT ha hb,
    JS.mix_lb (by norm_num) hS hT ha hb (r:=1/2) (by constructor <;> norm_num)]

/-- Rigidity of mixed area for unit bodies, with no smoothness assumption. -/
theorem mixed_eq_iff (hS : PR.Solid S) (hT : PR.Solid T)
    (ha : volume.real S=1) (hb : volume.real T=1) :
    mixed S T = 1 ↔ ∃ z, T=(fun x => x+z) '' S := by
  let C := JS.mix S T (1/2)
  have hc : IsCompact C := (hS.compact.smul _).add (hT.compact.smul _)
  have hv : Convex ℝ C := (hS.convex.smul _).add (hT.convex.smul _)
  have h := midpoint hS hT ha hb
  constructor
  · intro he
    refine BG.equal_volume (by norm_num) hS.compact hT.compact hc hS.convex hT.convex hv
      hS.pos (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1-1/2) (by norm_num)
      (fun _ hx _ hy => Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy))
      (ha.trans hb.symm) ?_
    unfold C
    linarith only [h,he,ha]
  rintro ⟨z,hz⟩
  have hs : C ⊆ BL.shell S ((1/2:ℝ) • z) 1 := by
    unfold C JS.mix
    rw [hz]
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,hS.convex hx hy (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2)
      (by norm_num),?_⟩
    simp only [one_smul,show (1:ℝ)-1/2=1/2 by norm_num,smul_add]
    abel
  have hu := measureReal_mono (μ:=volume) hs (BL.shell_compact hS _ _).measure_lt_top.ne
  rw [BL.shell_vol _ _ zero_le_one,one_pow,one_mul,ha] at hu
  unfold C at hu
  linarith only [h,hu,mixed_ge hS hT ha hb]

end Plane

end Planar.KL
