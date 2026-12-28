import IACCut
import YKCore
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}

variable {U : Set (Space n)} {G : Dir n → ℝ}

def radial_price (K C T : Set (Space n)) (δ : ℝ) (F : Dir n → ℝ) (ω : Dir n) :=
  |(radial T ω-radial C ω)/δ-radial K ω*F ω|

theorem radial_price_int [Nontrivial (Space n)] (_hn : 0<n) (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : PR.Solid C) (hz : 0∈interior C) (ht : PR.Solid T) (hw : 0∈interior T)
    (δ : ℝ) (hf : MemLp F 2 (σ n)) : Integrable (radial_price K C T δ F) (σ n) := by
  have hr : Continuous (radial K) := LD.rep_cont (chart hk hi)
  have hs' : Continuous (radial C) := LD.rep_cont (chart hs hz)
  have ht' : Continuous (radial T) := LD.rep_cont (chart ht hw)
  have h₁ : Integrable (fun ω => (radial T ω-radial C ω)/δ) (σ n) :=
    ((ht'.sub hs').div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hr.continuousOn
  have h₂ := (hf.integrable (by norm_num)).bdd_mul hr.aestronglyMeasurable
    ⟨M,fun ω => hM ω (mem_univ _)⟩
  unfold radial_price
  simpa only [mul_assoc] using (h₁.sub h₂).abs

theorem radial_join_bound [Nontrivial (Space n)] (hn : 0<n) (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : PR.Solid C) (hz : 0∈interior C) (ht : PR.Solid T) (hw : 0∈interior T)
    (hu : PR.Solid U) (hy : 0∈interior U)
    (hd : 0<δ) (hf : MemLp F 2 (σ n)) (hg : MemLp G 2 (σ n)) (x : Space n)
    {r : ℝ} (hr : 0<r) (hr' : closedBall 0 r ⊆ T) :
    (∫ ω, radial_price K C U δ (F+G) ω ∂σ n) ≤
      (∫ ω, radial_price K C T δ F ω ∂σ n) + (∫ ω, radial_price K (adjoin T x) U δ G ω ∂σ n) +
      (n:ℝ)/r^(n-1)*(volume.real (adjoin T x \ T)/δ) := by
  have hp := solid ht x
  have hx := interior_mono (left T x) hw
  obtain ⟨hp₁,hp₂⟩ := power_mass hn hp hx
  obtain ⟨ht₁,ht₂⟩ := power_mass hn ht hw
  have he : (∫ ω, (power (adjoin T x) ω-power T ω)/δ ∂σ n) =
      (n:ℝ)*(volume.real (adjoin T x \ T)/δ) := by
    rw [integral_div,integral_sub hp₁ ht₁,hp₂,ht₂,
      measureReal_diff (left T x) ht.compact.measurableSet hp.compact.measure_lt_top.ne]
    ring
  have h₁ := radial_price_int hn hk hi hs hz ht hw δ hf
  have h₂ := radial_price_int hn hk hi hp hx hu hy δ hg
  have h₁₂ : Integrable (fun ω => radial_price K C T δ F ω + radial_price K (adjoin T x) U δ G ω) (σ n) :=
    h₁.add h₂
  have h₃ : Integrable (fun ω => (power (adjoin T x) ω-power T ω)/δ) (σ n) :=
    (hp₁.sub ht₁).div_const _
  have h₄ : Integrable (fun ω => (power (adjoin T x) ω-power T ω)/δ/r^(n-1)) (σ n) :=
    h₃.div_const _
  rw [div_mul_eq_mul_div,←he,←integral_div,←integral_add h₁ h₂,←integral_add h₁₂ h₄]
  refine integral_mono (radial_price_int hn hk hi hs hz hu hy δ (hf.add hg)) (h₁₂.add h₄) (fun ω => ?_)
  simp only [radial_price,Pi.add_apply]
  have hrad (V : Set (Space n)) (hv : PR.Solid V) (hv' : 0∈interior V)
      {a : ℝ} (ha : 0≤a) (hh : a • ω.1 ∈ V) : a≤radial V ω := by
    have hh' := gauge_le_one_of_mem hh
    rw [gauge_smul_of_nonneg ha,smul_eq_mul] at hh'
    simpa only [radial,reach,one_div] using
      (le_div_iff₀ (gauge_good hv hv' (dir_nz ω))).mpr hh'
  have hlow : r≤radial T ω := hrad T ht hw hr.le (hr' (by
    rw [mem_closedBall,dist_zero_right,norm_smul,norm_eq_of_mem_sphere,
      Real.norm_of_nonneg hr.le,mul_one]))
  have hhigh := hrad _ hp hx (hr.le.trans hlow) (left T x (ray ht hw (dir_nz ω)).2)
  have hm := div_nonneg (sub_nonneg.mpr hhigh) hd.le
  have hgap := div_le_div_of_nonneg_right (OP.power_lower hr hlow hhigh hn) hd.le
  rw [mul_div_assoc,mul_comm (r^(n-1))] at hgap
  let a := (radial T ω-radial C ω)/δ-radial K ω*F ω
  let b := (radial U ω-radial (adjoin T x) ω)/δ-radial K ω*G ω
  let c := (radial (adjoin T x) ω-radial T ω)/δ
  have h : (radial U ω-radial C ω)/δ-radial K ω*(F ω+G ω) = a+b+c := by
    unfold a b c
    ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ((abs_of_nonneg hm).le.trans ((le_div_iff₀ (pow_pos hr _)).mpr hgap)))

end Planar.IAC
