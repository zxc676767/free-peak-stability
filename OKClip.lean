import OKFiber


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}


def folded (u γ b e d ρ t : ℝ) := shell (fold u γ e d ρ) (-NK.vec (γ*b)) (t+γ*b)

theorem clip_shell {W : Set E} (hW : W ⊆ LB.slice u (γ*d) 1)
    (hg : 0≤γ) (ht : 0<t+γ*b) :
    shell W (-NK.vec (γ*b)) (t+γ*b) ∩ LB.slice u (γ*side u γ b d t) t =
    shell (W ∩ {x : E | 0≤ -(γ*b)+(t+γ*b)*x 0}) (-NK.vec (γ*b)) (t+γ*b) := by
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨x,⟨hx,by simpa only [PiLp.add_apply,PiLp.neg_apply,NK.vec0,PiLp.smul_apply,smul_eq_mul]
      using h.1.1⟩,rfl⟩
  rintro ⟨x,⟨hx,h⟩,rfl⟩
  have ha : x∈blade u γ 0 d := ⟨hW hx,by simpa only [mem_setOf_eq,mul_zero,zero_mul]
    using (show γ*0*x 1 ≤ x 0 by simpa using (hW hx).1.1)⟩
  have hz := (mem_tilt hg (le_refl (0:ℝ)) ht).mp (show -NK.vec (γ*b)+(t+γ*b) • x
    ∈ tilted u γ b 0 d t from ⟨x,ha,rfl⟩)
  refine ⟨⟨x,hx,rfl⟩,⟨?_,hz.1.2⟩,hz.2⟩
  simpa only [PiLp.add_apply,PiLp.neg_apply,NK.vec0,PiLp.smul_apply,smul_eq_mul] using
    (show 0 ≤ -(γ*b)+(t+γ*b)*x 0 from h)

theorem folded_diffs (hg : 0≤γ) (ht : 0<t+γ*b) (hu : 0<u)
    (hd : 0≤d) (he : 0≤e) (h : γ*e*(1+u)≤1) (hr : ρ∈Icc (0:ℝ) 1) :
    let D := LB.slice u (γ*side u γ b d t) t
    let B := tilted u γ b e d t
    let V := folded u γ b e d ρ t
    volume.real (D \ V) = volume.real (D \ B) ∧ volume.real (V \ D) = volume.real (B \ D) := by
  intro D B V
  have h₁ := (blade_solid hu hg he hd h).1
  have h₂ := fold_solid hu hg he hd h hr
  have hB : IsCompact B := shell_compact h₁ _ _
  have hV : IsCompact V := shell_compact h₂ _ _
  have hD : IsCompact D := LB.compact ..
  have hf := fold_fiber hg he hr u d
  have ht' : volume.real B = volume.real V := by
    unfold B V tilted folded
    rw [shell_vol _ _ ht.le,shell_vol _ _ ht.le,hf.vol h₁.compact h₂.compact]
  have hi : volume.real (B ∩ D) = volume.real (V ∩ D) := by
    unfold B V D tilted folded
    rw [clip_shell (W:=blade u γ e d) (u:=u) (d:=d) inter_subset_left hg ht,
      clip_shell (W:=fold u γ e d ρ) (u:=u) (d:=d) inter_subset_left hg ht,shell_vol _ _ ht.le,shell_vol _ _ ht.le]
    congr 1
    have hcl : IsClosed {x : E | 0≤ -(γ*b)+(t+γ*b)*x 0} := isClosed_le continuous_const (by fun_prop)
    refine Fiber.vol ?_ (h₁.compact.inter_right hcl) (h₂.compact.inter_right hcl)
    intro x
    obtain ⟨c,hc⟩ := hf x
    refine ⟨c,fun z w hz hw hy => ?_⟩
    simp only [mem_inter_iff,mem_setOf_eq,hc z w hz hw hy,hz,hw]
  have ha := measureReal_diff_add_inter (μ:=volume) hB.measurableSet hD.measure_lt_top.ne
  have hb := measureReal_diff_add_inter (μ:=volume) hV.measurableSet hD.measure_lt_top.ne
  have hc := measureReal_diff_add_inter (μ:=volume) hD.measurableSet hB.measure_lt_top.ne
  have hd := measureReal_diff_add_inter (μ:=volume) hD.measurableSet hV.measure_lt_top.ne
  rw [inter_comm D B] at ha
  rw [inter_comm D V] at hb
  exact ⟨by linarith only [ha,hb,hi],by linarith only [hc,hd,hi,ht']⟩

end Planar.OK
