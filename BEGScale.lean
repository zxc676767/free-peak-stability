import BEGBase
import BDIBase
import NNStrip
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEF
open Dimension NP NJ NI
variable {n : ℕ} {ι : Type} {L : ι → Dual (n+1)}
    {A B : Set (Space (n+1))} {h w : ι → ℝ} {i : ι} {t : ℝ}

variable {l : Dual (n+1)}

theorem mass_smul (ha : PR.Solid A) (ht : 0<t) (F : NN.Frame l) :
    mass (t • A) F=t^n*mass A F := by
  have hv : supVal (t • A) l=t*supVal A l := by
    simpa only [Set.zero_smul_set ha.nonempty,zero_add,zero_mul] using
      OU.layer_support ha ha le_rfl ht l
  have he : sectionAt (t • A) F=t • sectionAt A F := by
    ext x
    constructor
    · rintro ⟨_,⟨⟨z,hz,rfl⟩,he⟩,rfl⟩
      change l (t • z)=supVal (t • A) l at he
      rw [hv,map_smul,smul_eq_mul] at he
      exact ⟨_,⟨z,⟨hz,mul_left_cancel₀ ht.ne' he⟩,rfl⟩,by dsimp only;rw [map_smul];rfl⟩
    rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    refine ⟨t • z,⟨⟨z,hz.1,rfl⟩,?_⟩,by dsimp only;rw [map_smul];rfl⟩
    change l (t • z)=supVal (t • A) l
    rw [hv,map_smul,smul_eq_mul,show l z=supVal A l from hz.2]
  rw [mass,he,smul_volume _ ht.le,mass,mul_div_assoc]

end Planar.BEF

namespace Planar.BEG
open Dimension NP NJ NI
variable {n : ℕ} {ι : Type} {L : ι → Dual (n+1)}
    {A B : Set (Space (n+1))} {h w : ι → ℝ} {i : ι} {t : ℝ}

theorem area_smul (ht : 0<t) (F : NN.Frame (L i)) (h : ι → ℝ) :
    F.area (t • h)=t^n*F.area h := by
  have he : F.ht (t • h)=t • F.ht h := by
    ext j
    simp only [NN.Frame.ht,Pi.smul_apply,smul_eq_mul]
    ring
  rw [NN.Frame.area,he,cell_smul _ _ ht,smul_volume _ ht.le,NN.Frame.area,mul_div_assoc]

theorem positive_iff [Fintype ι] (H : ON.Fan A B L h w) (F : NN.Frame (L i)) :
    0<F.area h ↔ Facet L h i := by
  have hk : PR.Solid (cell L h) := H.endpoints.1.symm ▸ H.left
  obtain ⟨q,hq⟩ := NN.exists_strict hk.compact (H.proper _) hk.pos.ne'
  refine ⟨fun ha => ?_,NN.area_pos F hk.compact⟩
  refine (F.alternative hk.compact (BDI.proper (facets H zero_lt_one) hq i F)).resolve_right ?_
  intro hz
  rw [NN.Frame.area,hz,zero_div] at ha
  exact lt_irrefl _ ha

end Planar.BEG
