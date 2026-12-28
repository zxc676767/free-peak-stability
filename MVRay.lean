import MVFirst

/-! At an interior point of the translated first-variation image every
direction can be realized, up to a positive scale, by a strictly concave
profile. A small correction in the opposite direction absorbs a fixed
strictly concave summand. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.MT.Var
variable {I : Set ℝ} {R w : ℝ → ℝ} {n k : ℕ} {η : ℕ → ℝ → ℝ}

theorem ray (h : System I n w η k) (hr : Adm I R)
    (hc : 0 ∈ interior (C I n w η k R)) (v : Coord k) :
    ∃ (S : ℝ → ℝ) (a : ℝ), Adm I S ∧ StrictConcaveOn ℝ I S ∧ 0 < a ∧
      a • first I n w η k R (fun t => S t - R t) = v := by
  obtain ⟨G,hG,hG'⟩ := strict_profile h.dom
  let b := first I n w η k R G - first I n w η k R R
  have ht : Tendsto (fun x : ℝ => x • (v-b)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_id.smul (continuous_const (y:=v-b)) |>.tendsto
      (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨x,hx,P,hP,hp⟩ := (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧
    x • (v-b) ∈ C I n w η k R from
      inter_mem self_mem_nhdsWithin (ht (mem_interior_iff_mem_nhds.mp hc))).exists
  have ha : 0 < (1+x)⁻¹ := by positivity
  have hd : 0 < x/(1+x) := by positivity
  have he : (1+x)⁻¹+x/(1+x) = 1 := by field_simp
  have hs := adm_add (adm_mul ha.le hP) (adm_mul hd.le hG)
  refine ⟨_,(x/(1+x))⁻¹,hs,(adm_mul ha.le hP).conc.add_strictConcaveOn
    (strict_mul hd hG'),inv_pos.mpr hd,?_⟩
  rw [first_sub h hr hs,first_mix h hr hP hG ha.le hd.le he,hp,smul_smul,
    inv_mul_eq_div,← smul_add,sub_add_cancel,inv_smul_smul₀ hd.ne']

end Planar.MT.Var
