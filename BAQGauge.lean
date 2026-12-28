import BAQMass
import ODGauge
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension JS JGTV ND Ref BP
variable {n : ℕ} {s u v y c : ℝ} {f : Space n → ℝ}
  {F : ℕ → Space n → ℝ} {U : ℕ → Set (Space n)} {a : ℝ}


/-- Compensate the trial volume exactly, keeping the physical coefficient
of every positive level fixed. -/
def shift (s u v : ℝ) (f : Space n → ℝ) (D : Set (Space n)) :=
  clockAt s u v f -
    Real.log (amount s u v f (clockAt s u v f) * volume.real D) / (1+(n:ℝ)*s)

theorem normalized (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hk : 0<slopeF s u v f) {W D : Set (Space n)}
    (hW : PR.Solid W) (hv : volume.real W = volume.real D) :
    let d := shift s u v f D
    M f * Real.exp d * Real.exp (s*d)^n * (JGTV.scale s u v f)^n *
      volume.real W * BP.moment n (T s) 0 = 1 := by
  intro d
  have hp : 0 < amount s u v f (clockAt s u v f) * volume.real D := by
    rw [← hv]
    exact mul_pos (mul_pos (mul_pos (pow_pos hk n) (Real.exp_pos _))
      (mass_pos (T_arc s) hs)) hW.pos
  have he : amount s u v f d * volume.real D = 1 := by
    let x := amount s u v f (clockAt s u v f) * volume.real D
    have hh : (1+(n:ℝ)*s)*d = (1+(n:ℝ)*s)*clockAt s u v f - Real.log x := by
      unfold d shift x
      rw [mul_sub,mul_div_cancel₀ _ hs.ne']
    rw [amount,hh,Real.exp_sub,Real.exp_log (show 0 < x from hp)]
    calc
      _ = x / x := by unfold x amount; ring
      _ = 1 := div_self hp.ne'
  rw [amount,exp_split,← scale_pow hf hn u v,← hv] at he
  convert he using 1
  ring

open BL BP
theorem gauge_fit (hn : 0<n) (hf : Law s f) (hs : 0<1+(n:ℝ)*s)
    {W : Set (Space n)} (hW : PR.Solid W) (h₀ : 0∈W) (p : Space n)
    {d k : ℝ} (hk : 0<k)
    (he : M f * Real.exp d * Real.exp (s*d)^n*k^n*volume.real W*BP.moment n (T s) 0=1) :
    ∃ g : Space n → ℝ, Law s g ∧ mean g = Center.mu n s ∧ M g=M f*Real.exp d ∧
      (∀ y, -d<y → HI.slice g (M f) y=shell W p (k*(T s y+T (-s) d))) ∧
      (∀ y, y< -d → HI.slice g (M f) y=∅) := by
  let A := dilate W 0 k
  let B := dilate A 0 (Real.exp (s*d))
  have hB : PR.Solid B := (hW.dilation 0 hk).dilation 0 (Real.exp_pos _)
  have hA₀ : 0 ∈ A := ⟨0,h₀,by simp [hom]⟩
  have hB₀ : 0 ∈ B := ⟨0,hA₀,by simp [hom]⟩
  let m := M f*Real.exp d
  have hm : 0<m := mul_pos hf.M_eq.1 (Real.exp_pos _)
  have hv : m*volume.real B*BP.moment n (T s) 0 = 1 := by
    have h₁ (D : Set (Space n)) (r : ℝ) (hr : 0<r) :
        volume.real (dilate D 0 r)=r^n*volume.real D := by
      simpa only [dilate,hom,smul_zero,add_zero,shell,zero_add] using shell_vol D 0 hr.le
    unfold B A m
    rw [h₁ _ _ (Real.exp_pos _),h₁ _ _ hk]
    simpa only [mul_assoc] using he
  let g := TD.gauge s m B p
  obtain ⟨hg,hM,he'⟩ := TD.gauge_law hn hs hm hB hB₀ hv p
  have heq (y : ℝ) : M f*Real.exp (-y)=m*Real.exp (-(d+y)) := by
    rw [neg_add,Real.exp_add,Real.exp_neg d]
    unfold m
    field_simp;ring
  refine ⟨g,hg,he',hM,?_,?_⟩
  · intro y hy
    have hd : 0 < d+y := by linarith only [hy]
    have hslice : HI.slice g (M f) y = shell B p (T s (d+y)) := by
      ext x
      rw [HI.slice,mem_setOf_eq,heq]
      exact TD.level_gauge hm hB hB₀ hd
    rw [hslice,V.Free.shell_scale A p s d y]
    simp only [A,shell,dilate,image_image,hom,smul_zero,add_zero,smul_smul,BP.high,
      mul_comm (T s y+T (-s) d) k]
  intro y hy
  refine Set.eq_empty_iff_forall_not_mem.mpr ?_
  intro x hx
  rw [HI.slice,mem_setOf_eq,heq] at hx
  have hh : 1 < Real.exp (-(d+y)) := Real.one_lt_exp_iff.mpr (by linarith only [hy])
  exact (not_le.mpr (lt_mul_of_one_lt_right hm hh)) (hx.trans ((hg.M_eq.2 x).trans_eq hM))



theorem trial (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hk : 0<slopeF s u v f) {W D : Set (Space n)}
    (hW : PR.Solid W) (h₀ : 0∈W) (hv : volume.real W = volume.real D) (p : Space n) :
    let d := shift s u v f D
    ∃ g : Space n → ℝ, Law s g ∧ mean g = Center.mu n s ∧ M g=M f*Real.exp d ∧
      (∀ y, -d<y → HI.slice g (M f) y=shell W p (JGTV.scale s u v f*(T s y+T (-s) d))) ∧
      (∀ y, y< -d → HI.slice g (M f) y=∅) :=
  gauge_fit hn hf hs hW h₀ p (scale_pos hf hk) (normalized hn hs hf hk hW hv)

end Planar.BAQ
