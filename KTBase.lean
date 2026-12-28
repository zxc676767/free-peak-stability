import JSMeanBudget
import BGEqual

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KT
open Dimension ND BP Ref CX
variable {n : ℕ} {s u v a b l r x y d c t k L δ : ℝ}
  {A B C : Set (Space n)} {f : Space n → ℝ}


/-- One-sided planar estimate with dilation drift at strictly positive excess. -/
def Small : Prop :=
  ∀ A B : Set (ℝ × ℝ), IsCompact A → IsCompact B → Convex ℝ A → Convex ℝ B →
    volume.real A=1 → volume.real B=1 → ∀ δ : ℝ, 0<δ → δ≤1/16 →
    volume.real ((1/2:ℝ) • A + (1-1/2:ℝ) • B) ≤ 1+δ →
    ∃ (z : ℝ × ℝ) (d : ℝ), 0<d ∧ |d^2-1| ≤ 100*Real.sqrt δ ∧
      volume.real (A \ ((fun p => z+d • p) '' B)) ≤ 5000*Real.sqrt δ

theorem eq_midpoint (hn : 0<n) (hA : PR.Solid A) (hB : PR.Solid B)
    (ha : volume.real A=1) (hb : volume.real B=1)
    (hm : volume.real (JS.mix A B (1/2)) ≤ 1) :
    ∃ w, HG.delta (BL.shell A w 1) B=0 := by
  have hc : IsCompact (JS.mix A B (1/2)) := (hA.compact.smul _).add (hB.compact.smul _)
  have hv : Convex ℝ (JS.mix A B (1/2)) := (hA.convex.smul _).add (hB.convex.smul _)
  obtain ⟨z,hz⟩ := BG.equal_volume hn hA.compact hB.compact hc hA.convex hB.convex hv hA.pos
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1-1/2 by norm_num) (by norm_num)
    (fun _ hx _ hy => Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy))
    (ha.trans hb.symm) (hm.trans_eq ha.symm)
  have he : BL.shell A z 1 = B := by
    rw [hz,BL.shell]
    simp only [one_smul,add_comm z]
  exact ⟨z,by simp [he,HG.delta]⟩

theorem large (hA : PR.Solid A) (hB : PR.Solid B) (ha : volume.real A=1)
    (hb : volume.real B=1) (hd : 1/16≤δ) :
    ∃ w, HG.delta (BL.shell A w 1) B ≤ 10200*Real.sqrt δ := by
  refine ⟨0,?_⟩
  have ha' := measureReal_mono (μ:=volume) (show A \ B ⊆ A from diff_subset) hA.compact.measure_lt_top.ne
  have hb' := measureReal_mono (μ:=volume) (show B \ A ⊆ B from diff_subset) hB.compact.measure_lt_top.ne
  have ht : 1/4≤Real.sqrt δ := Real.le_sqrt_of_sq_le (by linarith)
  simp only [BL.shell,one_smul,zero_add,Set.image_id',HG.delta]
  linarith only [ha',hb',ha,hb,ht]

end Planar.KT
