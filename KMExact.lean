import KMNormal

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

variable {η ρ : ℝ} {z : E} {i : Face}

def input (γ η : ℝ) (z : E) (p : ℝ → E) (L r t : ℝ) : Set ℝ :=
  Icc (-L) L ∩ {h | γ • z + (r*t) • p h ∈ model γ η t}

theorem exact_window (S : Strip i p L ρ) (M : Bounded B η z)
    (hg : 0 < γ) (hr : r ∈ Ioc (0:ℝ) 1) (ht : 0 < t)
    (hc : B*γ ≤ ρ*(r*t)) :
    input γ η z p L (radial i r) t =
      Icc (-(γ*rate i η z/(radial i r*t))) L ∧
    volume.real (input γ η z p L (radial i r) t) = L+γ*rate i η z/(radial i r*t) := by
  let u := radial i r
  obtain ⟨hu,hv⟩ := radial_bounds i hr
  have hu' : 0 < u := hr.1.trans_le hu
  have h0 := mul_pos hu' ht
  have hm : B*γ ≤ ρ*(u*t) := hc.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu ht.le) S.pos.le)
  have ht' : 0 ≤ t-γ*η := by
    have h := hm.trans ((mul_le_of_le_one_left h0.le S.small).trans
      (mul_le_of_le_one_left ht.le hv))
    linarith only [h,mul_le_mul_of_nonneg_right ((le_abs_self _).trans M.param) hg.le]
  have hd : |γ*rate i η z/(u*t)| ≤ L := by
    rw [abs_div,abs_of_pos h0,abs_mul,abs_of_pos hg,div_le_iff₀ h0]
    calc
      _ ≤ B*γ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (M.rates i) hg.le
      _ ≤ _ := hm.trans (mul_le_mul_of_nonneg_right S.side h0.le)
  let v := γ*rate i η z/(u*t)
  have he : input γ η z p L u t = Icc (-v) L := by
    ext h
    simp only [input,mem_inter_iff,mem_setOf_eq,model_iff]
    have had : h ∈ Icc (-L) L → (u*t*outer i (p h) ≤ t*base i+γ*rate i η z ↔ -v ≤ h) := by
      intro hh
      have hb : u*t*base i = t*base i := by
        rw [mul_comm u, mul_assoc t]; exact congrArg (t*·) (radial_base i r)
      rw [S.graph h hh,mul_sub,hb,show -v = -(γ*rate i η z)/(u*t) by rw [neg_div]]
      rw [div_le_iff₀ h0]
      constructor <;> intro hj <;> linarith only [hj]
    constructor
    · rintro ⟨hh,_,ha⟩
      exact ⟨(had hh).mp (ha i),hh.2⟩
    intro hh
    have hh' : h ∈ Icc (-L) L := ⟨(neg_le_neg (abs_le.mp hd).2).trans hh.1,hh.2⟩
    refine ⟨hh',ht',fun j => ?_⟩
    by_cases he' : j = i
    · subst j
      exact (had hh').mpr hh.1
    have h1 := mul_le_mul_of_nonneg_left (S.margin h hh' j he') h0.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht.le hv)
      (base_nonneg j)
    have h3 := mul_le_mul_of_nonneg_right (abs_le.mp (M.rates j)).1 hg.le
    change u*t*outer j (p h) ≤ _
    change u*t*base j ≤ _ at h2
    linarith only [h1,h2,h3,hm]
  refine ⟨he,?_⟩
  rw [he,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr (show -v ≤ L by
    exact (neg_le_abs _).trans hd)),sub_neg_eq_add]
end Planar.JW.Patch
