import PWUpper
import NSFinite
import LCResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PW
open Dimension ND JS
variable {s c C u v b : ℝ} {B L : ℝ → ℝ}
  {F : ℕ → Space 2 → ℝ} {ε : ℕ → ℝ}

theorem Sequential.mono (h : Sequential s C) (hb : C≤b) : Sequential s b := by
  intro G hG
  obtain ⟨k,hk,ht⟩ := h G hG
  exact ⟨k,hk,fun a ha => ht _ (hb.trans_lt ha)⟩

theorem Sequential.bound (h : Sequential s C) (hs : 0<1+((2:ℕ):ℝ)*s)
    (hr : Roots 2 s u v) : NC.ceiling 2 s u v ≤ C := by
  obtain ⟨hf,hc,_⟩ := NC.bounds le_rfl hs hr
  by_contra! hh
  obtain ⟨r,h₁,h₂⟩ := exists_between (max_lt (hf.trans_le hc) hh)
  exact not_le_of_gt h₂ ((h.mono ((le_max_right _ _).trans h₁.le)).ceiling hs
    ((le_max_left _ _).trans_lt h₁) hr)

theorem Sequential.limsup (h : Sequential s C) (hs : 0<1+((2:ℕ):ℝ)*s) :
    limsup (fun ε => FP.modulus 2 s ε / Real.sqrt ε) (𝓝[>] (0:ℝ)) ≤ C := by
  obtain ⟨u,v,hr⟩ := roots_exist (by decide) hs
  obtain ⟨hf,hc,hl,hu,_⟩ := NC.bounds le_rfl hs hr
  have hnn := (hl 0 hf).mono fun _ he => he.le
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ hnn)
    ((hu b ((h.bound hs hr).trans_lt hb)).mono fun _ he => he.le)

theorem limit (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L) (hp : LX.Peak B L c)
    (h : Sequential s (OK.sharp s B L c)) :
    Tendsto (fun ε => FP.modulus 2 s ε / Real.sqrt ε) (𝓝[>] (0:ℝ))
      (𝓝 (OK.sharp s B L c)) := by
  have hs' : 0<1+2*s := by simpa using hs
  refine tendsto_order.2 ⟨?_,h.above hs (OK.positive hs' hp)⟩
  obtain ⟨u,_,hu⟩ := (hq.trapezoid hs' hp.1).2
  intro b hb
  filter_upwards [hu b hb] with ε he
  exact he.2.2.trans_le (div_le_div_of_nonneg_right
    (HB.modulus_le (by decide) hs he.1 he.2.1.le) (Real.sqrt_nonneg _))

theorem matching (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L) (hp : LX.Peak B L c)
    (h : Sequential s (OK.sharp s B L c)) (hr : Roots 2 s u v) :
    NC.floor 2 s u v=OK.sharp s B L c ∧ NC.ceiling 2 s u v=OK.sharp s B L c :=
  (NC.convergence_iff le_rfl hs hr _).mp (limit hs hq hp h)

theorem common_limit (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L) (hp : LX.Peak B L c)
    (h : Sequential s (OK.sharp s B L c)) (hr : Roots 2 s u v) :
    let a := OK.sharp s B L c
    Tendsto (NC.normalized (FP.modulus 2 s)) (𝓝[>] (0:ℝ)) (𝓝 a) ∧
    Tendsto (NC.normalized (NC.geometric 2 s u v)) (𝓝[>] (0:ℝ)) (𝓝 a) ∧
    Tendsto (NC.normalized (NS.game 2 s)) (𝓝[>] (0:ℝ)) (𝓝 a) ∧
    Tendsto (NC.normalized (OK.trapModulus s)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have ha := limit hs hq hp h
  exact ⟨ha,((NC.endpoints (by decide) hs hr _).2.2).mp ha,
    ((NS.plane_reduction (by decide) hs _).2.2).mp ha,
    OK.trap_limit (by simpa using hs) hq hp⟩

end Planar.PW