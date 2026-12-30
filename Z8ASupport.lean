import Z8ARank
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8A
open ND Dimension
variable {n : ℕ} {f : Space n → ℝ} {x y z a b p q t u v : ℝ}

open JA

def Q (f : Space n → ℝ) (x : ℝ) := quantile (law f) (Real.exp x)

theorem exp_mem (hx : x < 0) : Real.exp x ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.exp_pos x,Real.exp_lt_one_iff.mpr hx⟩

theorem secant (h : Law 0 f) (hv : 0 < BL.variance f)
    (hx : x < -1) (hy : -1 < y) (hy' : y < 0) :
    (Q f (-1) - Q f x)/(-1-x) ≤ (Q f y - Q f (-1))/(y+1) := by
  have hu := exp_mem (hx.trans (by norm_num))
  have hi := rank h hv hu.1 ((qle h hu _).mp le_rfl)
    (Real.exp_lt_exp.mpr hx) (Real.exp_le_exp.mpr hy.le) (exp_mem hy').2
  simp only [Real.log_exp] at hi
  rw [div_le_div_iff₀ (sub_pos.mpr hx) (by linarith : 0 < y+1)]
  unfold Q
  linarith only [hi]

theorem support (h : Law 0 f) (hv : 0 < BL.variance f) :
    ∃ a : ℝ, ∀ x : ℝ, x < 0 → Q f (-1) + a*(x+1) ≤ Q f x := by
  let S := (fun x => (Q f (-1) - Q f x)/(-1-x)) '' Iio (-1:ℝ)
  have hn : S.Nonempty := ⟨_,(-2:ℝ),show (-2:ℝ) < -1 by norm_num,rfl⟩
  have hu (y : ℝ) (hy : -1 < y) (hy' : y < 0) :
      ∀ x ∈ S, x ≤ (Q f y - Q f (-1))/(y+1) := by
    rintro _ ⟨x,hx,rfl⟩
    exact secant h hv hx hy hy'
  have hb : BddAbove S := ⟨_,hu (-1/2) (by norm_num) (by norm_num)⟩
  refine ⟨sSup S,?_⟩
  intro x hx
  rcases lt_trichotomy x (-1) with hl|hl|hl
  · have ht : (Q f (-1) - Q f x)/(-1-x) ≤ sSup S :=
      le_csSup hb ⟨x,hl,rfl⟩
    linarith only [(div_le_iff₀ (sub_pos.mpr hl)).mp ht]
  · simp [hl]
  · exact (le_sub_iff_add_le'.mp ((le_div_iff₀ (by linarith : 0 < x+1)).mp
      (csSup_le hn (hu x hl hx))))

end Planar.Z8A
