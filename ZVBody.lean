import ZVFit
import OPBlend
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZV
open Ref PC
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


theorem shell_center {n : ℕ} (A : Set (Space n)) (x : Space n) (u a t : ℝ) :
    shell (center A ((u/a) • x)) (u • x) t =
      shell A ((u*(1-t/a)) • x) t := by
  rw [center_eq,shell,shell,image_image]
  apply congrArg (fun f : Space n → Space n => f '' A)
  funext p
  rw [smul_add,smul_neg,smul_smul,←add_assoc,←sub_eq_add_neg,←sub_smul]
  congr 2
  ring

theorem bodies (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hr : Recovery Y 0 2 F E d R)
    (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (x : Space (m+2)) :
    ∀ᶠ j in atTop, ∃ W : Set (Space (m+2)), PR.Solid W ∧ 0∈W ∧
      volume.real W≤volume.real Y+1 ∧ ∀ y>0, ZU.model s (l j) (d j) (G j) x y =
        shell W ((l j*d j) • x) (T s y+2*l j) := by
  let t := XT.cut (m+2) s
  have ht : 0<t := (XT.cut_spec hs).1
  let A := fun j => ON.segment (R j).A (R j).B (phase s (l j) t)
  have hu (j) := (R j).G.H.left
  have hv (j) := (R j).G.H.right
  have hi (j) := Ioo_subset_Icc_self (phase_in s (hl j) ht)
  have ha : ∀ j, PR.Solid (A j) := fun j => OQ.stable (hu j) (hv j) (hi j)
  have he : Near Y A := hr.nearA.interval hr.nearB hk hu hv hi
  obtain ⟨r,hp,hsub⟩ := PC.inner hk hz ha he
  let v := fun j => (l j*d j/(T s t+2*l j)) • x
  have hq : Tendsto v atTop (𝓝 0) := by
    have hden : Tendsto (fun j => T s t+2*l j) atTop (𝓝 (T s t)) := by
      simpa only [mul_zero,add_zero] using (hl'.const_mul 2).const_add (T s t)
    simpa only [zero_mul,zero_div,zero_smul] using
      (((hl'.mul hd').div hden (T_pos s ht).ne').smul
        (tendsto_const_nhds (x:=x)))
  filter_upwards [hG,hsub,hq.eventually (closedBall_mem_nhds (0:Space (m+2)) hp),
    (he.mass hk ha).eventually_lt_const (lt_add_one _)] with j hj hsub' hx hmass
  refine ⟨center (A j) (v j),OP.center_body (ha j) _,?_,?_,?_⟩
  · change v j+0∈A j
    rw [add_zero];exact hsub'.2 hx
  · rw [OP.center_vol];exact hmass.le
  intro y _
  unfold v
  rw [shell_center]
  unfold ZU.model
  rw [PC.sections (R j) (hl j) hj.2 ht]

end Planar.ZV
