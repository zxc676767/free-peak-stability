import ODFit
import OCShift
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

variable {X Y : Set (Space 2)} {r t : ℝ}
open JS LP

theorem translated (hx : PR.Solid X) (p : Space 2) : PR.Solid (move p X) :=
  ⟨(move_body (LH.body hx) _).compact,(move_body (LH.body hx) _).convex,
    by rw [move_vol];exact hx.pos⟩

theorem segment_solid (hx : PR.Solid X) (hy : PR.Solid Y)
    (vx : volume.real X=1) (vy : volume.real Y=1) (hr : r∈Icc (0:ℝ) 1) :
    PR.Solid (mix X Y r) :=
  ⟨(hx.compact.smul _).add (hy.compact.smul _),
    (hx.convex.smul _).add (hy.convex.smul _),
    lt_of_lt_of_le zero_lt_one (mix_lb (by decide) hx hy vx vy hr)⟩

theorem segment_support (hx : PR.Solid X) (hy : PR.Solid Y)
    (hc : PR.Solid (mix X Y r)) (hr : r∈Icc (0:ℝ) 1) (p : Dual 2) :
    supVal (mix X Y r) p=r*supVal X p+(1-r)*supVal Y p := by
  obtain ⟨x,hm,h₁,ha⟩ := sup_bound hx p
  obtain ⟨y,hn,h₂,hb⟩ := sup_bound hy p
  obtain ⟨z,hz,h₃,hmax⟩ := sup_bound hc p
  have hl : r • x+(1-r) • y ∈ mix X Y r :=
    Set.add_mem_add (Set.smul_mem_smul_set hm) (Set.smul_mem_smul_set hn)
  rw [h₁,h₂,h₃]
  apply le_antisymm
  · rcases hz with ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha u hu) hr.1)
      (mul_le_mul_of_nonneg_left (hb v hv) (sub_nonneg.mpr hr.2))
  simpa only [map_add,map_smul,smul_eq_mul] using hmax _ hl

def shiftedLevel (X Y : Set (Space 2)) (w z : Space 2) (r : ℝ) :=
  move (z+(2*r-1) • w) (mix X Y r)

theorem segment_formula (hx : PR.Solid X) (hy : PR.Solid Y)
    (vx : volume.real X=1) (vy : volume.real Y=1) (hr : r∈Icc (0:ℝ) 1)
    (w z : Space 2) (ht : 0<t) (p : Dual 2) :
    supVal (shiftedLevel X Y w z r) p=supVal (move z (mix X Y (1/2))) p+
      t*((2*r-1)*pairChange X Y w t p) := by
  have h {s} (hs : s∈Icc (0:ℝ) 1) := segment_solid hx hy vx vy hs
  rw [shiftedLevel,OC.shifted (h hr),OC.shifted (h (s:=1/2) (by norm_num)),
    segment_support hx hy (h hr) hr,
    segment_support hx hy (h (s:=1/2) (by norm_num)) (by norm_num),pairChange,map_add,map_smul,smul_eq_mul]
  field_simp
  ring

end Planar.OD
