import LVDiv
import LUResult
import LKLevels
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LU
open Dimension ND
variable {n : ℕ} {A B C : Set (Space n)} {s u v t : ℝ}

open JS LT LK JGTV
open scoped NNReal RealInnerProductSpace

def normalized (f : Space n → ℝ) (t : ℝ) (e : Space n ≃L[ℝ] Space n) (z : Space n) :=
  aff e z '' unitLevel f t

def good (u v R D s : ℝ) (f : Space n → ℝ) (e : Space n ≃L[ℝ] Space n) (z : Space n) :=
    let A := normalized f u e z
    let B := normalized f v e z
    let C := mix A B (1/2)
    MeasurePreserving e volume volume ∧
    PR.Solid A ∧ PR.Solid B ∧ volume.real A=1 ∧ volume.real B=1 ∧
    C ⊆ closedBall 0 R ∧ volume.real C ≤ 2 ∧ 0<V.errorV s f ∧
    volume.real C-1≤D*(Real.sqrt (V.errorV s f))^2

theorem normalized_near (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∃ R : ℝ, 0<R ∧ ∃ D : ℝ, 0<D ∧ ∀ᶠ f in near n s,
      ∃ e z, good u v R D s f e z := by
  obtain ⟨_,_,R,hR,hN⟩ := LS.normalize hn
  obtain ⟨D,hD,hb⟩ := near_bm hn hs h
  have ht := (error_limit n s).const_mul D
  rw [mul_zero] at ht
  refine ⟨R,hR,D,hD,?_⟩
  filter_upwards [near_data n s,near_cross hn hs h,hb,ht.eventually_lt_const zero_lt_one]
    with f hf hk hq he
  have hl (t) (hp : 0<t) (hv : volume.real (H s u v f 0 t)=1) :
      PR.Solid (unitLevel f t) ∧ volume.real (unitLevel f t)=1 := by
    rw [← body_eq hn hf.1 hp hk.1 hk.2.1 hv]
    exact ⟨HG.body_solid hf.1 (scale_pos hf.1 hk.1) hk.2.1 0 (MT.T_mem _ hp),hv⟩
  obtain ⟨h₁,h₂⟩ := H_unit hf.1 hn h.lo h.hi hk.1 0
  have hv := h.lo.trans h.hi
  have hm := hq 0 (1/2) (by norm_num)
  rw [body_eq hn hf.1 h.lo hk.1 hk.2.1 h₁,body_eq hn hf.1 hv hk.1 hk.2.1 h₂] at hm
  obtain ⟨ha,va⟩ := hl u h.lo h₁
  obtain ⟨hb,vb⟩ := hl v hv h₂
  change D * V.errorV s f < 1 at he
  have hlt := hm.2.trans (show 1+D*V.errorV s f ≤ 2 by linarith only [he])
  obtain ⟨e,hE,z,_,hZ⟩ := hN _ (mix_solid ha hb hm.1) hm.1 hlt
  refine ⟨e,z,hE,solid_aff hE z ha,solid_aff hE z hb,
    (volume_aff hE z _).trans va,(volume_aff hE z _).trans vb,?_⟩
  simp only [normalized,mix_aff,volume_aff hE,Real.sq_sqrt hf.2.le]
  exact ⟨hZ,hlt,hf.2,by linarith only [hm.2]⟩

end Planar.LU
