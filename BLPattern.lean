import BPBase
import BLRemove
import BLCross
import PRCont

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

def diff (n : ℕ) (F G : ℝ → ℝ) (t : ℝ) :=
  if 0 < t then Real.exp (-t) * ((G t)^n - (F t)^n) else 0

theorem diff_exp (n : ℕ) (F G : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    Real.exp t * diff n F G t = (G t)^n - (F t)^n := by
  rw [diff,if_pos ht,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

theorem diff_zero (hf : Arc s F) (hg : Arc s G) :
    diff n F G =ᵐ[volume] 0 ↔ ∀ t > 0, F t ^ n = G t ^ n := by
  constructor
  · intro h
    have he : (fun t => F t ^ n) =ᵐ[volume.restrict (Ioi (0:ℝ))] (fun t => G t ^ n) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae h] with t ht hz
      exact (sub_eq_zero.mp ((diff_exp n F G ht).symm.trans (by rw [hz];simp))).symm
    intro t ht
    exact Measure.eqOn_open_of_ae_eq he isOpen_Ioi ((PR.cont hf).pow n) ((PR.cont hg).pow n) ht
  · intro h
    filter_upwards with t
    by_cases ht : 0 < t
    · simp [diff,ht,h t ht]
    simp [diff,ht]

theorem pattern (hn : 0 < n) (hf : Arc s F) (hg : Arc s G) (h : Cross F G)
    (hd : Balanced (diff n F G)) : ∃ a b, Pattern (diff n F G) a b := by
  have neg (t) (ht : 0 < t) : diff n F G t < 0 ↔ G t < F t := by
    rw [← mul_lt_mul_iff_of_pos_left (Real.exp_pos t),mul_zero,diff_exp n F G ht,sub_neg]
    exact pow_lt_pow_iff_left₀ (hg.pos _ ht).le (hf.pos _ ht).le hn.ne'
  have hm (x y z : ℝ) (hx : 0 < x) (hxy : x < y) (hyz : y < z)
      (h1 : diff n F G x < 0) (h2 : diff n F G z < 0) : diff n F G y < 0 :=
    (neg y (hx.trans hxy)).mpr (h.mid x y z hx hxy hyz ((neg x hx).mp h1)
      ((neg z (hx.trans (hxy.trans hyz))).mp h2))
  have ht (x y z : ℝ) (hx : 0 < x) (hxy : x < y) (hyz : y < z)
      (h1 : diff n F G x < 0) (h2 : 0 ≤ diff n F G y) :
      Real.exp y * diff n F G y ≤ Real.exp z * diff n F G z := by
    have hy := hx.trans hxy
    have hz := hy.trans hyz
    have hle := not_lt.mp (mt (neg y hy).mpr (not_lt.mpr h2))
    rw [diff_exp n F G hy,diff_exp n F G hz]
    exact gap_pow n (hf.pos _ hy).le (hf.pos _ hz).le hle (hg.mono hy hz hyz.le)
      (h.tail _ _ _ hx hxy hyz ((neg x hx).mp h1) hle)
  rcases hd.pattern (d:=0) le_rfl (fun _ ht => by simp [diff,not_lt.mpr ht.le])
      (fun _ ht => False.elim (ht.1.asymm ht.2)) hm ht (by simp [diff]) with
    ⟨_,he⟩|⟨a,b,_,hp⟩
  · have hh : diff n F G = 0 := by
      ext t
      by_cases ht : 0 < t
      · simp [diff,ht,(diff_zero hf hg).mp he t ht]
      simp [diff,ht]
    rw [hh]
    exact ⟨0,0,le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl,
      fun _ _ _ _ _ => by simp⟩
  exact ⟨a,b,hp⟩

end Planar.BL
