import OKDown


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

open LB.Patch
variable {K J A B : Set E} {z : E}

theorem down_shell (ht : 0<t) :
    down (shell K z t) ⊆ shell (down K) (NK.vec (z 0)) t := by
  rintro w ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,h₁,h₂,h₃,h₄⟩
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at h₁ h₂ h₄
  have h₅ : b 0=a 0 := mul_left_cancel₀ ht.ne' (by linarith only [h₁,h₂] : t*b 0=t*a 0)
  have h₆ : 0≤b 1-a 1 := nonneg_of_mul_nonneg_right (by linarith only [h₃,h₄]) ht
  refine ⟨point (a 0) (b 1-a 1),⟨a,ha,b,hb,rfl,h₅,h₆,rfl⟩,?_⟩
  ext i
  fin_cases i
  · exact h₁
  change 0+t*(b 1-a 1)=w 1
  linarith only [h₄]

theorem down_tile : down (tile u γ v t) ⊆ tile u γ (NK.vec (v 0)) t := by
  rintro z ⟨a,ha,b,hb,h₁,h₂,h₃,h₄⟩
  rw [mem_tile,h₁] at ha
  rw [mem_tile,h₂] at hb
  rw [mem_tile,NK.vec0,NK.vec1,mul_zero,add_zero]
  exact ⟨ha.1,ha.2.1,h₃,by linarith only [ha.2.2.1,hb.2.2.2,h₄]⟩

theorem tile_convex (u γ t : ℝ) (v : E) : Convex ℝ (tile u γ v t) := by
  intro x hx y hy α β hα hβ he
  have hh := tile_mix hα hβ he hx hy
  rwa [← add_mul,he,one_mul] at hh

theorem down_delta (hK : IsCompact K) (hJ : IsCompact J)
    (hA : IsCompact A) (hB : IsCompact B) (cK : Convex ℝ K) (cJ : Convex ℝ J)
    (e₁ : volume.real K=volume.real A) (e₂ : volume.real J=volume.real B)
    (h₁ : down K⊆A) (h₂ : down J⊆B) :
    HG.delta A B ≤ HG.delta K J := by
  have hsub : down (K ∩ J) ⊆ A ∩ B := by
    rintro z ⟨a,ha,b,hb,hw⟩
    exact ⟨h₁ ⟨a,ha.1,b,hb.1,hw⟩,h₂ ⟨a,ha.2,b,hb.2,hw⟩⟩
  have hm := measureReal_mono (μ:=volume) hsub (hA.inter hB).measure_lt_top.ne
  rw [down_vol (hK.inter hJ) (cK.inter cJ)] at hm
  have hk := measureReal_diff_add_inter (μ:=volume) hJ.measurableSet hK.measure_lt_top.ne
  have hj := measureReal_diff_add_inter (μ:=volume) hK.measurableSet hJ.measure_lt_top.ne
  have ha := measureReal_diff_add_inter (μ:=volume) hB.measurableSet hA.measure_lt_top.ne
  have hb := measureReal_diff_add_inter (μ:=volume) hA.measurableSet hB.measure_lt_top.ne
  rw [inter_comm J K] at hj
  rw [inter_comm B A] at hb
  unfold HG.delta
  linarith only [hm,hk,hj,ha,hb,e₁,e₂]

def Compressed (K A : Set E) : Prop :=
  IsCompact K ∧ IsCompact A ∧ Convex ℝ K ∧ volume.real K=volume.real A ∧ down K⊆A

theorem Compressed.delta (h : Compressed K A) (h' : Compressed J B) :
    HG.delta A B≤HG.delta K J :=
  down_delta h.1 h'.1 h.2.1 h'.2.1 h.2.2.1 h'.2.2.1 h.2.2.2.1 h'.2.2.2.1 h.2.2.2.2 h'.2.2.2.2

theorem compressed_empty : Compressed ∅ ∅ := by
  exact ⟨isCompact_empty,isCompact_empty,convex_empty,rfl,by simp [down]⟩

theorem compressed_shell (h : Solid K) (ht : 0<t) (z : E) :
    Compressed (shell K z t) (shell (down K) (NK.vec (z 0)) t) := by
  refine ⟨shell_compact h _ _,shell_compact (down_solid h) _ _,?_,?_,down_shell ht⟩
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ α β hα hβ he
    refine ⟨_,h.convex ha hb hα hβ he,?_⟩
    simp only [smul_add,smul_smul]
    have hv : α • z+β • z=z := by rw [← add_smul,he,one_smul]
    rw [mul_comm α t,mul_comm β t]
    nth_rw 1 [← hv]
    abel
  rw [shell_vol _ _ ht.le,shell_vol _ _ ht.le,down_vol h.compact h.convex]

theorem compressed_tile (u γ t : ℝ) (v : E) :
    Compressed (tile u γ v t) (tile u γ (NK.vec (v 0)) t) :=
  ⟨tile_compact ..,tile_compact ..,tile_convex ..,by rw [tile,tile,LP.move_vol,LP.move_vol],down_tile⟩

end Planar.OK
