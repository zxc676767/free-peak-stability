import JPFMix
import JHLaw

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {R T : Measure ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


open JG
variable {x y : Vec k}

theorem dens_pos (hn : 0 < n) : 0 < dens n k x ↔ 0 ≤ x ∧ 0 < tail n k x := by
  rw [dens]
  have hd := JH.F_pos hn
  split_ifs with hx
  · rw [div_pos_iff_of_pos_right hd,mul_pos_iff_of_pos_left (Real.exp_pos _)]
    exact (and_iff_right hx).symm
  simp [hx]

theorem log_dens (hn : 0 < n) (hx : 0 < dens n k x) :
    Real.log (dens n k x) = -JH.S k x + Real.log (tail n k x) - Real.log (JH.F n n) := by
  obtain ⟨hx,ht⟩ := (dens_pos hn).mp hx
  rw [dens,if_pos hx,Real.log_div (by positivity) (JH.F_pos hn).ne',
    Real.log_mul (Real.exp_pos _).ne' ht.ne',Real.log_exp]

theorem density_shape (hn : 0 < n) (k : ℕ) :
    ConcaveOn ℝ {x | 0 < dens n k x} (fun x => Real.log (dens n k x)) := by
  let K := {x | 0 < dens n k x}
  have mix {x y : Vec k} (hx : x ∈ K) (hy : y ∈ K)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
      a • x+b • y ∈ K ∧
      a * Real.log (dens n k x) + b * Real.log (dens n k y) ≤ Real.log (dens n k (a • x+b • y)) := by
    rcases ha.eq_or_lt with h|ha
    · subst a;simp at he;subst b;simpa using hy
    rcases hb.eq_or_lt with h|hb
    · subst b;simp at he;subst a;simpa using hx
    obtain ⟨hx₀,hx'⟩ := (dens_pos hn).mp hx
    obtain ⟨hy₀,hy'⟩ := (dens_pos hn).mp hy
    have h : tail n k x ^ a * tail n k y ^ b ≤ tail n k (a • x+b • y) := by
      unfold tail
      rw [S_mix,show (n:ℝ)-(a*JH.S k x+b*JH.S k y) = a*(n-JH.S k x)+b*(n-JH.S k y)
        by linear_combination -(n:ℝ)*he]
      exact F_mix _ _ _ ha hb he
    have hp := mul_pos (Real.rpow_pos_of_pos hx' a) (Real.rpow_pos_of_pos hy' b)
    have hz := (dens_pos hn).mpr ⟨add_nonneg (smul_nonneg ha.le hx₀) (smul_nonneg hb.le hy₀),
      hp.trans_le h⟩
    have hl := Real.log_le_log hp h
    rw [Real.log_mul (Real.rpow_pos_of_pos hx' _).ne' (Real.rpow_pos_of_pos hy' _).ne',
      Real.log_rpow hx',Real.log_rpow hy'] at hl
    refine ⟨hz,?_⟩
    rw [log_dens hn hx,log_dens hn hy,log_dens hn hz,S_mix]
    linarith only [hl,congrArg (fun z => z * Real.log (JH.F n n)) he]
  exact ⟨fun _ hx _ hy _ _ ha hb he => (mix hx hy ha hb he).1,
    fun _ hx _ hy _ _ ha hb he => (mix hx hy ha hb he).2⟩

end Planar.JP
