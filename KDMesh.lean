import KDCurvature

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KD


variable {x y z a b t u v r p q : ℝ} {W F G H D : ℝ → ℝ}
def frac (m i : ℕ) := (i:ℝ)/((m:ℝ)+2)
def P (m i : ℕ) (z : ℝ × ℝ) := (1-frac m i)*z.1+frac m i*z.2
def step (W : ℝ → ℝ) (m i : ℕ) (z : ℝ × ℝ) := W (P m (i+1) z)-W (P m i z)

variable {m i : ℕ} {d : ℝ × ℝ}

theorem ratio_in (hi : i ≤ m+2) : frac m i ∈ I := by
  have hh : (i:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast hi
  exact ⟨by unfold frac;positivity,(div_le_one (by positivity : 0 < (m:ℝ)+2)).mpr hh⟩

theorem mesh_mem (hd : d.1 ∈ I ∧ d.2 ∈ I) (hi : i ≤ m+2) : P m i d ∈ I :=
  mix_mem (ratio_in hi) hd.1 hd.2

theorem mesh_eq (m i : ℕ) (d : ℝ × ℝ) :
    P m i d + P m (i+2) d = 2*P m (i+1) d := by
  simp only [P,frac,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem mesh_first (m : ℕ) (d : ℝ × ℝ) : P m 0 d = d.1 := by simp [P,frac]
theorem mesh_last (m : ℕ) (d : ℝ × ℝ) : P m (m+2) d = d.2 := by
  have he : frac m (m+2) = 1 := by
    unfold frac;push_cast; exact div_self (by positivity)
  simp [P,he]

theorem step_anti (h : ConcaveOn ℝ I W) (hd : d.1 ∈ I ∧ d.2 ∈ I)
    (hi : i ≤ m) : 0 ≤ step W m i d - step W m (i+1) d := by
  have hf := h.2 (mesh_mem (m:=m) (i:=i) hd (by omega))
    (mesh_mem (m:=m) (i:=i+2) hd (by omega))
    (show 0 ≤ (1:ℝ)/2 by norm_num) (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hf
  rw [show (1:ℝ)/2*P m i d+1/2*P m (i+2) d = P m (i+1) d by
    linarith only [mesh_eq m i d]] at hf
  unfold step
  linarith only [hf]
end Planar.KD
