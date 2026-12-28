import QIProcess

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
variable {m n : ℕ}

/-- Every continuous linear map into a finite-dimensional space kills
the full tail after a finite prefix. Otherwise one can normalize the
images of counterexamples while the inputs converge coordinatewise to 0. -/
theorem tail_zero (L : SeqR →L[ℝ] Vec m) :
    ∃ n, 0 < n ∧ ∀ x, pre n x = 0 → L x = 0 := by
  by_contra h
  have he (n : ℕ) : ∃ x, pre (n+1) x = 0 ∧ ‖L x‖ = 1 := by
    have hn : ¬∀ x, pre (n+1) x = 0 → L x = 0 := fun hn => h ⟨n+1,Nat.succ_pos _,hn⟩
    push_neg at hn
    obtain ⟨x,hx,hne⟩ := hn
    refine ⟨‖L x‖⁻¹ • x,?_,?_⟩
    · change ‖L x‖⁻¹ • pre (n+1) x = 0
      rw [hx,smul_zero]
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  choose z hz hu using he
  have ht : Tendsto z atTop (𝓝 (0:SeqR)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with j hj
    exact (congrFun (hz j) ⟨i,Nat.lt_succ_of_le hj⟩).symm
  have hl := (L.continuous.continuousAt.tendsto.comp ht).norm
  simp only [Function.comp_apply,hu,map_zero,norm_zero] at hl
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hl)

def pad (n : ℕ) : Vec n →ₗ[ℝ] SeqR where
  toFun x i := if h : i < n then x ⟨i,h⟩ else 0
  map_add' x y := by
    ext i
    by_cases h : i < n <;> simp [h]
  map_smul' a x := by
    ext i
    by_cases h : i < n <;> simp [h]

theorem prefix_factor (L : SeqR →L[ℝ] Vec m) :
    ∃ n, 0 < n ∧ ∃ F : Vec n →ₗ[ℝ] Vec m, ⇑L = F ∘ pre n := by
  obtain ⟨n,hn,h⟩ := tail_zero L
  refine ⟨n,hn,L.toLinearMap.comp (pad n),?_⟩
  funext x
  change L x = L (pad n (pre n x))
  rw [← sub_eq_zero,← map_sub]
  apply h
  ext i
  change x i - pad n (pre n x) i = 0
  simp [pad,i.isLt,pre]

end Planar.QP
