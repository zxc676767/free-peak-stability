import LJAverage

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise NNReal
namespace Planar.LQ
open Dimension

variable {n : ℕ} {r R t s u v a b c D ε ρ : ℝ}
  {A C : Set (Space n)} {x y z w : Space n} {X F : Space n → Space n}

theorem radial (ha : IsCompact A) (ca : Convex ℝ A)
    (hr : 0<ρ) (hB : closedBall (0:Space n) ρ ⊆ A)
    (ht : 0<t) (ht' : t<1) (hx : t • x ∉ A) :
    (1-t)*ρ ≤ infDist x A - infDist (t • x) A := by
  have hz : (0:Space n) ∈ A := hB (mem_closedBall_self hr.le)
  have hu := sub_pos.mpr ht'
  obtain ⟨p,hp,hd⟩ := ha.exists_infDist_eq_dist ⟨0,hz⟩ x
  rw [dist_eq_norm] at hd
  have he (α : ℝ) (hα : 0≤α) (hle : α*‖x-p‖≤ρ) :
      t • p + (1-t) • (α • (x-p)) ∈ A := by
    have hh : α • (x-p) ∈ closedBall (0:Space n) ρ := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hα]
      exact hle
    exact ca hp (hB hh) ht.le hu.le (by ring)
  have hlt : (1-t)*ρ < t*‖x-p‖ := by
    by_contra! h
    have h₁ : t/(1-t)*‖x-p‖ ≤ ρ := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hu,mul_comm ρ];exact h
    have h₂ := he _ (div_pos ht hu).le h₁
    rw [smul_smul,mul_div_cancel₀ _ hu.ne',smul_sub,add_sub_cancel] at h₂
    exact hx h₂

  have hpos : 0<‖x-p‖ := pos_of_mul_pos_right ((mul_pos hu hr).trans hlt) ht.le
  have hb := he _ (div_pos hr hpos).le (div_mul_cancel₀ ρ hpos.ne').le
  have h := infDist_le_dist_of_mem (x:=t • x) hb
  have hnn : 0 ≤ t-(1-t)*(ρ/‖x-p‖) := by
    rw [sub_nonneg,← mul_div_assoc,div_le_iff₀ hpos]
    exact hlt.le
  rw [dist_eq_norm,← sub_sub,← smul_sub,smul_smul,← sub_smul,norm_smul,
    Real.norm_of_nonneg hnn,sub_mul,mul_assoc,div_mul_cancel₀ _ hpos.ne'] at h
  rw [hd]
  linarith only [h,mul_le_of_le_one_left hpos.le ht'.le]

theorem deeper (ha : IsCompact A) (ca : Convex ℝ A) (hn : A.Nonempty)
    (hr : 0<r) (hx : x ∉ A) :
    ∃ y, dist y x = r ∧ r ≤ infDist y A := by
  obtain ⟨z,hz,hd⟩ := ha.exists_infDist_eq_dist hn x
  have hp := (ha.isClosed.not_mem_iff_infDist_pos hn).mp hx
  rw [hd,dist_eq_norm] at hp
  let t := r/‖x-z‖
  have ht : 0<t := div_pos hr hp
  have hh : t*‖x-z‖=r := div_mul_cancel₀ _ hp.ne'
  let y := x + t • (x-z)
  refine ⟨y,?_,?_⟩
  · rw [dist_eq_norm,show y-x=t • (x-z) by unfold y;abel,norm_smul,Real.norm_of_nonneg ht.le,hh]
  obtain ⟨p,hp',hy⟩ := ha.exists_infDist_eq_dist hn y
  have hu : 0<1+t := by positivity
  have hm := ca hp' hz (inv_pos.mpr hu).le (div_pos ht hu).le
    (show (1+t)⁻¹+t/(1+t)=1 by field_simp)
  have h := infDist_le_dist_of_mem (x:=x) hm
  have he : x-((1+t)⁻¹ • p + (t/(1+t)) • z) = (1+t)⁻¹ • (y-p) := by
    apply smul_right_injective (Space n) hu.ne'
    dsimp only
    rw [smul_sub,smul_add,smul_inv_smul₀ hu.ne',smul_smul,mul_div_cancel₀ _ hu.ne',
      smul_inv_smul₀ hu.ne',add_smul,one_smul]
    unfold y
    rw [smul_sub]
    abel
  rw [hd,dist_eq_norm,dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hu.le),
    ← div_eq_inv_mul,le_div_iff₀ hu] at h
  rw [hy,dist_eq_norm]
  linarith only [h,hp,hh]

end Planar.LQ
