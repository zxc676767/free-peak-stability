import BPContinuity
import BPStrict

/-! Boundary charts and the unique correction of the mean by a positive shift. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

def inflate (b : ℝ) := b/(1-b)

theorem inflate_pos (hb : b ∈ Ioo (0:ℝ) 1) : 0 < inflate b :=
  div_pos hb.1 (sub_pos.mpr hb.2)

theorem inflate_mono (hb : b ∈ Ioo (0:ℝ) 1) (hc : c ∈ Ioo (0:ℝ) 1) (h : b ≤ c) :
    inflate b ≤ inflate c := by
  rw [inflate,inflate,div_le_div_iff₀ (sub_pos.mpr hb.2) (sub_pos.mpr hc.2)]
  linarith only [h]

theorem flat_unit (n : ℕ) (s : ℝ) : avg n (flat s 0) = 0 :=
  (avg_congr (G := fun _ => 1) n (fun _ h => flat_zero s h)).trans (unit_avg n)

theorem flat_T (hs : 0 < 1+(n:ℝ)*s) : avg n (flat s 1) = Center.mu n s := by
  rw [flat_one,ref_avg hs]

theorem flat_avg_eq (n : ℕ) (s : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) :
    avg n (flat s b) = avg n (low s (inflate b)) := by
  rw [avg_congr (G:=fun y => (1/b) * low s (inflate b) y) n
    (fun _ hy => flat_low s hb hy),avg_scale _ _ (one_div_pos.mpr hb.1)]

theorem flat_var_eq (n : ℕ) (s : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) :
    var n (flat s b) = var n (low s (inflate b)) := by
  rw [var_congr (G:=fun y => (1/b) * low s (inflate b) y) n
    (fun _ hy => flat_low s hb hy),var_scale _ _ (one_div_pos.mpr hb.1)]

theorem shift_avg_eq (n : ℕ) (s : ℝ) (hu : u < 1) :
    avg n (blend s 1 u) = avg n (high s (inflate u)) := by
  rw [blend_high_eq s hu,avg_scale _ _ (sub_pos.mpr hu),inflate]

theorem shift_var_eq (n : ℕ) (s : ℝ) (hu : u < 1) :
    var n (blend s 1 u) = var n (high s (inflate u)) := by
  rw [blend_high_eq s hu,var_scale _ _ (sub_pos.mpr hu),inflate]

theorem flat_inc (hs : 0 < 1+(n:ℝ)*s) (hb : b ∈ Ioo (0:ℝ) 1)
    (hc : c ∈ Icc b 1) : avg n (flat s b) ≤ avg n (flat s c) := by
  rw [flat_avg_eq n s hb]
  have ha := inflate_pos hb
  rcases hc.2.eq_or_lt with he|he
  · rw [he,flat_one]
    apply avg_mono (low_arc s ha) (T_arc s) hs
    intro x y hx hxy
    rw [mul_comm _ (T s x),mul_comm _ (T s y)]
    exact (low_arc s ha).ratio x y hx hxy
  · have hh : c ∈ Ioo (0:ℝ) 1 := ⟨hb.1.trans_le hc.1,he⟩
    rw [flat_avg_eq n s hh]
    exact avg_mono (low_arc s ha) (low_arc s (inflate_pos hh)) hs
      (low_ratio s ha (inflate_mono hb hh hc.1))

theorem shift_strict (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hb : b ∈ J)
    (h : 0 < avg n (flat s b)) : StrictAntiOn (fun u => avg n (blend s b u)) J := by
  obtain ⟨x,y,hx,hy,hxy⟩ := exists_rise (flat_arc s hb) h
  intro u hu v hv huv
  refine avg_strict (blend_arc s hb hv) (blend_arc s hb hu) hn hs
    (blend_cont s v hb) (blend_cont s u hb) ?_ hx hy ?_
  · intro i j hi hij
    have h₀ : flat s b i ≤ flat s b j :=
      (flat_arc s hb).mono (mem_Ioi.mpr hi) (mem_Ioi.mpr (hi.trans hij)) hij.le
    unfold blend
    linarith only [mul_nonneg (sub_nonneg.mpr huv.le) (sub_nonneg.mpr h₀)]
  · unfold blend
    linarith only [mul_pos (sub_pos.mpr huv) (sub_pos.mpr hxy)]

end Planar.BP

