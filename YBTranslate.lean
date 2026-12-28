import YBTrace

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YB
open YH YJ
variable {n : ℕ} {s c d z t β : ℝ}

open Dimension ND NP NJ OP OQ QC
variable {K : Set (Space n)} {S H : ℕ → Set (Space n)} {δ : ℕ → ℝ}
  {F : Dir n → ℝ} {u : ℝ} {x : Space n}

private theorem scalar (a b : ℝ) :
    0≤|a-b|+|a+b|-2*|a| ∧ (|a-b|+|a+b|-2*|a|=0 ↔ |b|≤|a|) := by
  have h := abs_add_le (a-b) (a+b)
  have h' := abs_sub (a+b) (a-b)
  rw [show a-b+(a+b)=2*a by ring,abs_mul,abs_of_pos two_pos] at h
  rw [show a+b-(a-b)=2*b by ring,abs_mul,abs_of_pos two_pos] at h'
  refine ⟨sub_nonneg.mpr h,⟨fun he => by linarith only [h',he],?_⟩⟩
  intro he
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha] at he ⊢
    obtain ⟨hl,hr⟩ := abs_le.mp he
    rw [abs_of_nonneg (sub_nonneg.mpr hr),abs_of_nonneg (by linarith only [hl] : 0≤a+b)]
    ring
  rw [abs_of_nonpos ha] at he ⊢
  obtain ⟨hl,hr⟩ := abs_le.mp he
  rw [abs_of_nonpos (by linarith only [hl] : a-b≤0),abs_of_nonpos (by linarith only [hr] : a+b≤0)]
  ring

/-- Central symmetry permits an exact pointwise test for all optimal
translations, including cases where there is more than one. -/
theorem translation_iff (h : Motion K S H δ F)
    (hK : ∀ y∈K, -y∈K) (hF : ∀ᵐ ω ∂σ n, F (-ω)=F ω)
    (u : ℝ) (x : Space n) :
    QC.cost K F u x=QC.cost K F u 0 ↔ ∀ᵐ ω ∂σ n, |nu K 0 ω x| ≤ |F ω-u| := by
  let f := fun z ω => power K ω * |F ω-(u+nu K 0 ω z)|
  have hp (ω) : 0<power K ω := pow_pos (ray h.body h.interior (dir_nz ω)).1 _
  have hi (z) : Integrable (f z) (σ n) := by
    refine (residual_int h u z).abs.congr ?_
    filter_upwards with ω
    change |YJ.residual K F u z ω|=f z ω
    rw [YJ.residual,abs_mul,abs_of_pos (hp ω)]
  have he : QC.cost K F u x=QC.cost K F u (-x) := by
    refine ((ZT.antipodal n).integral_comp measurableEmbedding_neg (f x)).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [hF,ZT.nu_odd h.body h.interior hK] with ω hω hν
    simp only [f,ZT.power_even hK,hω,hν,ContinuousLinearMap.neg_apply,map_neg]
  let g := fun ω => f x ω+f (-x) ω-2*f 0 ω
  have hg : Integrable g (σ n) := ((hi x).add (hi (-x))).sub ((hi 0).const_mul 2)
  have h₀ (ω) : 0≤g ω ∧ (g ω=0 ↔ |nu K 0 ω x|≤|F ω-u|) := by
    have hh := scalar (F ω-u) (nu K 0 ω x)
    have hw : g ω=power K ω*(|F ω-u-nu K 0 ω x|+|F ω-u+nu K 0 ω x|-2*|F ω-u|) := by
      simp only [g,f,map_zero,map_neg,add_zero,←sub_sub,sub_neg_eq_add]
      ring
    rw [hw,mul_eq_zero,or_iff_right (hp ω).ne']
    exact ⟨mul_nonneg (hp ω).le hh.1,hh.2⟩
  have h₁ : (∫ ω, g ω ∂σ n)=QC.cost K F u x + QC.cost K F u (-x) - 2*QC.cost K F u 0 := by
    have ha : Integrable (fun ω => f x ω+f (-x) ω) (σ n) := (hi x).add (hi (-x))
    unfold g
    rw [integral_sub ha ((hi 0).const_mul 2),
      integral_add (hi x) (hi (-x)),integral_const_mul]
    rfl
  have h₂ : (∫ ω, g ω ∂σ n)=0 ↔ QC.cost K F u x=QC.cost K F u 0 := by
    rw [h₁,←he]
    constructor <;> intro he' <;> linarith only [he']
  rw [←h₂,integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω => (h₀ ω).1) hg]
  exact eventually_congr (Eventually.of_forall fun ω => (h₀ ω).2)

end Planar.YB
