import JGIntegrable

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

theorem S_abs_cont (hn : 0 < n) (hk : 0 < k) (h : k ≤ n) :
    (law h).map (S k) ≪ volume := by
  have hp : law h ≪ raw k := by rw [law_raw hn h];exact withDensity_absolutelyContinuous _ _
  refine (hp.map (S_meas k)).trans ?_
  rw [S_gammaSucc hk,HR.gammaSucc,HR.kernelLaw]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

theorem info_injective (hn : 0 < n) (h : k ≤ n) :
    ∀ᵐ x ∂law h, ∀ᵐ y ∂law h, info (dens n k) x = info (dens n k) y → S k x = S k y := by
  have he {x y : Vec k} (hx : 0 < tail n k x) (hy : 0 < tail n k y)
      (hh : S k x - Real.log (tail n k x) = S k y - Real.log (tail n k y)) : S k x = S k y := by
    rcases lt_trichotomy (S k x) (S k y) with ha|ha|ha
    · have h' : tail n k y ≤ tail n k x := F_mono _ (sub_le_sub_left ha.le _)
      linarith [Real.log_le_log hy h']
    · exact ha
    have h' : tail n k x ≤ tail n k y := F_mono _ (sub_le_sub_left ha.le _)
    linarith [Real.log_le_log hx h']
  filter_upwards [info_formula hn h,tail_pos hn h] with x hx hx'
  filter_upwards [info_formula hn h,tail_pos hn h] with y hy hy'
  rw [hx,hy,add_left_inj]
  exact he hx' hy'

theorem var_pos (hn : 0 < n) (hk : 0 < k) (h : k ≤ n) : 0 < var h := by
  letI := law_prob hn h
  have hp : 0 ≤ var h := integral_nonneg (fun _ => sq_nonneg _)
  refine hp.lt_of_ne ?_
  intro he
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (cent_int hn h (by decide : 0 < 2))).mp he.symm
  have he' : ∀ᵐ x ∂law h, info (dens n k) x = entropy (law h) (dens n k) :=
    ha.mono fun _ hx => sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  obtain ⟨x,hx,hx'⟩ := (he'.and (info_injective hn h)).exists
  have hz := S_abs_cont hn hk h (measure_singleton (S k x))
  rw [Measure.map_apply (S_meas k) (measurableSet_singleton _)] at hz
  obtain ⟨y,⟨hy,hy'⟩,hy''⟩ := ((he'.and hx').and (ae_iff.mpr (by simpa only [not_not,setOf_mem_eq] using hz) :
    ∀ᵐ y ∂law h, y ∉ S k ⁻¹' {S k x})).exists
  exact hy'' (hy' (hx.trans hy.symm)).symm

end Planar.JG
