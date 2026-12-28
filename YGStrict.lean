import YGRealize
import ZTAligned
import XVGlobal

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YG
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L E : ℝ}
  {F : Dir (m+2) → ℝ} {δ d l : ℕ → ℝ}
  {G : ℕ → Space (m+2) → ℝ} {R : ℕ → Trial m}

/-- Comparison with the median coefficient for precisely the same
recovered trace and energy. -/
theorem improved_iff (hk : PR.Solid K) (hz : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery K 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (hE : 0<E)
    (hm : (∫ ω, OP.power K ω*F ω ∂σ (m+2))=0) :
    (QC.best K F/volume.real K*XV.rate (m+2) s)/Real.sqrt E <
      (YJ.joint s K F/(2*volume.real K))/Real.sqrt E ↔
      ¬∃ x, QC.best K F=QC.cost K F 0 x := by
  have h := ZT.recovery_motion hk hz hf hr hd hd'
  have hp := hk.pos
  have hj := FG.J_pos hs
  have he : QC.best K F/volume.real K*XV.rate (m+2) s =
      QC.best K F*YH.price (m+2) s 0/(2*volume.real K) := by
    rw [XV.rate,YH.price_zero h.pos hs]
    field_simp
    left
    ring
  rw [he,div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hE),
    div_lt_div_iff_of_pos_right (mul_pos two_pos hp)]
  exact YJ.gap_iff h hs hm

theorem aligned_improved_iff (h : OP.Aligned K S T H δ F)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (hi : PC.Nonaffine K F) :
    let E := relaxed K F
    (QC.best K F/volume.real K*XV.rate (m+2) s)/Real.sqrt E <
      (YJ.joint s K F/(2*volume.real K))/Real.sqrt E ↔
      ¬∃ x, QC.best K F=QC.cost K F 0 x := by
  obtain ⟨R,_,hr,_⟩ := OU.realize h OQ.shrink_in OQ.shrink_lim hs
  exact improved_iff h.body h.center h.square hr (fun j => (OQ.shrink_in j).1)
    OQ.shrink_lim hs ((PC.energy_iff h).mpr hi) (ZT.aligned_mean h)

theorem strict_of_lower (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hi : PC.Nonaffine K F) (hdist : Lower s K F (relaxed K F))
    (hno : ¬∃ x, QC.best K F=QC.cost K F 0 x) :
    let E := relaxed K F
    let base := (QC.best K F/volume.real K*XV.rate (m+2) s)/Real.sqrt E
    let improved := (YJ.joint s K F/(2*volume.real K))/Real.sqrt E
    0<base ∧ base < improved ∧
      improved≤liminf (fun ε => FP.modulus (m+2) s ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) :=
  ⟨(XV.modulus_lower h hs hi).1,(aligned_improved_iff h hs hi).mpr hno,
    (modulus_of_lower h hs hi hdist).2⟩

theorem nonaffine_of_no_fit (h : OP.Aligned K S T H δ F)
    (hno : ¬∃ x, QC.best K F=QC.cost K F 0 x) : PC.Nonaffine K F := by
  rintro ⟨b,x,hx⟩
  have hn : 0<m+2 := by omega
  have hw := YR.affine_mass hn h.body h.center b x
  have hm := ZT.aligned_mean h
  have he : (∫ ω, OP.power K ω*F ω ∂σ (m+2)) =
      ∫ ω, OP.power K ω*(b+nu K 0 ω x) ∂σ (m+2) := by
    apply integral_congr_ae
    filter_upwards [hx] with ω hω
    rw [hω]
  rw [hm,hw] at he
  have hb := (mul_eq_zero.mp he.symm).resolve_left (mul_pos h.body.pos (Nat.cast_pos.mpr hn)).ne'
  subst b
  have hz : QC.cost K F 0 x=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with ω hω
    simp [hω]
  apply hno
  refine ⟨x,?_⟩
  rw [hz,QC.best]
  apply IsLeast.csInf_eq
  refine ⟨⟨0,x,hz.symm⟩,?_⟩
  rintro _ ⟨a,y,rfl⟩
  exact integral_nonneg fun ω => mul_nonneg (pow_nonneg
    (OP.ray h.body h.center (OP.dir_nz ω)).1.le _) (abs_nonneg _)

end Planar.YG
