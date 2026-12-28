import PEFacet
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PE
open Dimension NP NJ KY LD LY OD
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M R t : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ}
  {U V : Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

/-- A positively homogeneous angular cutoff. On unit covectors it
is one at the chosen normal and zero at distance at least ε. -/
def window (v : Dual 2) (ε : ℝ) (p : Dual 2) :=
  max 0 (‖p‖-‖p-‖p‖ • v‖/ε)

theorem window_cont (v : Dual 2) (ε : ℝ) : Continuous (window v ε) := by
  unfold window
  fun_prop

theorem window_hom (v : Dual 2) (ε : ℝ) (p : Dual 2) (r : ℝ) (hr : 0<r) :
    window v ε (r • p)=r*window v ε p := by
  have he (q : Dual 2) : ‖r • q‖=r*‖q‖ := by
    erw [norm_smul r q,Real.norm_eq_abs,abs_of_pos hr]
  rw [window,window,he,mul_smul,← smul_sub,he,mul_max_of_nonneg _ _ hr.le,
    mul_zero,mul_sub,mul_div_assoc]

theorem window_self {v : Dual 2} (hv : ‖v‖=1) (ε : ℝ) : window v ε v=1 := by
  simp [window,hv]

theorem window_zero {v p : Dual 2} (hp : ‖p‖=1) {ε : ℝ} (he : 0<ε) (hd : ε≤dist p v) :
    window v ε p=0 := by
  rw [window,hp,one_smul,← dist_eq_norm,max_eq_left (sub_nonpos.mpr ((one_le_div he).mpr hd))]

def wallTerm (v q : Dual 2) (x : Space 2) (A B c d ε : ℝ) :=
  facet (window v ε) q x A B c d

theorem wall_sweep (v q : Dual 2) (x : Space 2) (A B c ε : ℝ) {d : ℝ} (hd : d≤0) :
    Sweep (fun _ => wallTerm v q x A B c d ε) (wallTerm v q x A B c d ε) :=
  facet_sweep (window_cont v ε) (window_hom v ε) (fun _ => le_max_left _ _) q x A B c hd

theorem wall_contact (v q : Dual 2) (x : Space 2) (A B d ε : ℝ) {c : ℝ} (hc : 0≤c)
    (p : Dual 2) : 0≤wallTerm v q x A B c d ε p x :=
  facet_contact (w:=window v ε) (fun _ => le_max_left _ _) q x A B d hc p

theorem wall_value {v : Dual 2} (hv : ‖v‖=1) (q : Dual 2) (x y : Space 2)
    (A B c d ε : ℝ) : wallTerm v q x A B c d ε v y = c+d*axis q x A B y := by
  rw [wallTerm,facet,window_self hv,one_mul]

theorem wall_zero {v p : Dual 2} (hp : ‖p‖=1) {ε : ℝ} (he : 0<ε) (hd : ε≤dist p v)
    (q : Dual 2) (x y : Space 2) (A B c d : ℝ) : wallTerm v q x A B c d ε p y = 0 := by
  rw [wallTerm,facet,window_zero hp he hd,zero_mul]

end Planar.PE
