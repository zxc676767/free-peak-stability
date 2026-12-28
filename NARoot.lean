import NAMono
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NA
open Dimension ND Ref JS HG HI
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

def rad (f : Space n → ℝ) (A : Set (Space n)) :=
  (M f*volume.real A)^(1/(n:ℝ))

theorem rad_profile (s : ℝ) (f : Space n → ℝ) (y : ℝ) :
    rad f (level f y) = profile s f y := by
  rw [profile,Function.comp_apply,BP.radius,BP.K_T,rad]

theorem rad_pow (hn : 0<n) (hf : Law s f) (A : Set (Space n)) :
    rad f A ^ n = M f*volume.real A :=
  CX.rroot (mul_nonneg hf.M_eq.1.le measureReal_nonneg) hn

theorem rad_bm (hn : 0<n) (hf : Law s f) (ha : PR.Solid A) (hb : PR.Solid B)
    (hc : IsCompact C) (vc : Convex ℝ C) (hr : r ∈ Icc (0:ℝ) 1)
    (hm : ∀ x∈A, ∀ y∈B, r • x + (1-r) • y ∈ C) :
    r*rad f A+(1-r)*rad f B ≤ rad f C := by
  have he := ND.bm hn ha.compact hb.compact hc ha.convex hb.convex vc ha.pos hb.pos
    hr.1 (sub_nonneg.mpr hr.2) (by ring) hm
  unfold rad
  rw [Real.mul_rpow hf.M_eq.1.le measureReal_nonneg,
    Real.mul_rpow hf.M_eq.1.le measureReal_nonneg,Real.mul_rpow hf.M_eq.1.le measureReal_nonneg]
  linarith only [mul_le_mul_of_nonneg_left he
    (Real.rpow_nonneg hf.M_eq.1.le (1/(n:ℝ)))]

theorem chord_id (huv : u<v) (y : ℝ) :
    frac s u v y*T s v + (1-frac s u v y)*T s u = T s y := by
  have he : frac s u v y * (T s v - T s u) = T s y - T s u :=
    div_mul_cancel₀ _ (sub_pos.mpr (T_strict s huv)).ne'
  linarith

theorem chord_model (huv : u<v) (f : Space n → ℝ) (y : ℝ) :
    frac s u v y*secant s u v f v + (1-frac s u v y)*secant s u v f u =
      secant s u v f y := by
  simp only [secant,model,BP.high]
  linarith only [congrArg (fun w => slopeF s u v f*w) (chord_id (s:=s) huv y)]

theorem extrapolate (ht : 1<t) (he : t*x+(1-t)*y=a) :
    t⁻¹*a+(1-t⁻¹)*y=x := by
  have ht' : 0<t := by linarith
  field_simp
  linarith

theorem inv_range (ht : 1<t) : t⁻¹ ∈ Icc (0:ℝ) 1 :=
  ⟨(inv_pos.mpr (zero_lt_one.trans ht)).le,inv_le_one_of_one_le₀ ht.le⟩

theorem family_mono (ha : PR.Solid A) (hb : PR.Solid B) (hab : A⊆B)
    (s : ℝ) (h : u<v) : Monotone (family s u v A B) := by
  intro x y hxy
  unfold family
  split_ifs with hx hy
  · exact bridge_mono ha.convex hb.convex hab (div_le_div_of_nonneg_right
      (sub_le_sub ((T_strict s).monotone hxy) le_rfl) (sub_pos.mpr (T_strict s h)).le)
  · exact (hy (hx.trans_le hxy)).elim
  all_goals exact empty_subset _

theorem family_compact (ha : PR.Solid A) (hb : PR.Solid B) (s u v y : ℝ) :
    IsCompact (family s u v A B y) := by
  unfold family
  split
  · exact bridge_compact ha hb _
  · exact isCompact_empty
end Planar.NA
