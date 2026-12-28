import JSLocal
import JGTVSecant

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


open scoped Pointwise
open JGTV
variable {A B : Set (Space n)}


def mix (A B : Set (Space n)) (r : ℝ) := r • A + (1-r) • B

theorem mix_lb (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B)
    (ha' : volume.real A=1) (hb' : volume.real B=1) (hr : r ∈ Icc (0:ℝ) 1) :
    1≤volume.real (mix A B r) := by
  have hc : IsCompact (mix A B r) := (ha.compact.smul _).add (hb.compact.smul _)
  have hv : Convex ℝ (mix A B r) := (ha.convex.smul _).add (hb.convex.smul _)
  have hm := ND.bm hn ha.compact hb.compact hc ha.convex hb.convex hv ha.pos hb.pos
    hr.1 (sub_nonneg.mpr hr.2) (by ring)
    (fun x hx y hy => Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy))
  rw [ha',hb',Real.one_rpow,mul_one,mul_one,add_sub_cancel] at hm
  have h := one_le_pow₀ (n:=n) hm
  rwa [rroot measureReal_nonneg hn] at h

theorem param (ha : 0<a) (hab : a<b) (hc : 0≤c) (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ w ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc a b,
      w*a+(1-w)*b=t ∧ w*(a+c)/(t+c)=r := by
  let d := r*(b+c)+(1-r)*(a+c)
  have hd : 0<d := by
    unfold d
    nlinarith only [mul_nonneg hr.1 (sub_pos.mpr hab).le,ha,hc]
  have hp := add_pos_of_pos_of_nonneg ha hc
  have hq := add_pos_of_pos_of_nonneg (ha.trans hab) hc
  let w := r*(b+c)/d
  have hw : 0≤w := div_nonneg (mul_nonneg hr.1 hq.le) hd.le
  have hw' : w≤1 := (div_le_one hd).mpr (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hr.2) hp.le))
  have hl : a ≤ w*a+(1-w)*b := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw') (sub_pos.mpr hab).le]
  have hu : w*a+(1-w)*b ≤ b := by nlinarith only [mul_nonneg hw (sub_pos.mpr hab).le]
  refine ⟨w,⟨hw,hw'⟩,_,⟨hl,hu⟩,rfl,?_⟩
  rw [div_eq_iff (add_pos_of_pos_of_nonneg (ha.trans_le hl) hc).ne']
  dsimp [w]
  field_simp
  dsimp [d]
  ring

theorem mix_sub (hf : Law s f) (hu : 0<u) (hv : u<v) (hc : 0≤offsetF s u v f)
    (z : Space n) (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ y ∈ Icc u v, mix (H s u v f z u) (H s u v f z v) r ⊆ H s u v f z y := by
  obtain ⟨w,hw,t,ht,h₁,h₂⟩ := param (T_pos s hu) (T_strict s hv) hc hr
  have hu' := MT.T_mem s hu
  have hv' := MT.T_mem s (hu.trans hv)
  have ht' := PR.domain_convex s hu' hv' hw.1 (sub_nonneg.mpr hw.2) (by ring)
  rw [smul_eq_mul,smul_eq_mul,h₁] at ht'
  have hy : BP.time s t ∈ Icc u v := by
    exact ⟨(T_strict s).le_iff_le.mp (by rw [T_time ht']; exact ht.1),
      (T_strict s).le_iff_le.mp (by rw [T_time ht'];exact ht.2)⟩
  refine ⟨_,hy,?_⟩
  rw [H,H,H,T_time ht']
  have hm := HG.body_mix hf hc (scale s u v f) z hu' hv' ht' hw.1 hw.2 h₁
  dsimp only at hm
  rw [h₂] at hm
  rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
  exact hm x hx y hy

end Planar.JS
