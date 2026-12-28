import LDField
import PCPositive
import PDPrice
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QC
open Dimension ND NP NJ OP OQ BL HG
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ}

theorem common_area (ha : IsCompact A) (hb : IsCompact B) :
    LD.cost volume A B = HG.delta A B := by
  have hl : Integrable (LD.bit (A \ B)) volume :=
    LD.bit_int (ha.measurableSet.diff hb.measurableSet)
      (lt_of_le_of_lt (measure_mono diff_subset) ha.measure_lt_top)
  have hr : Integrable (LD.bit (B \ A)) volume :=
    LD.bit_int (hb.measurableSet.diff ha.measurableSet)
      (lt_of_le_of_lt (measure_mono diff_subset) hb.measure_lt_top)
  unfold LD.cost HG.delta
  rw [←LD.bit_mass (ha.measurableSet.diff hb.measurableSet),
    ←LD.bit_mass (hb.measurableSet.diff ha.measurableSet),←integral_add hl hr]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h₁ : x∈A <;> by_cases h₂ : x∈B <;> simp [LD.bit,indicator,h₁,h₂]

theorem gap (hn : 0<n) (ha : PR.Solid A) (hz : 0∈interior A)
    (hb : PR.Solid B) (hw : 0∈interior B) :
    delta A B = (∫ ω, |power A ω-power B ω| ∂σ n)/n := by
  letI : NeZero n := ⟨hn.ne'⟩
  have he := LD.cost_eq (prof ha hz) (prof hb hw)
  change LD.cost volume (center A 0) (center B 0)=
    ∫ ω : Dir n, |LD.primitive (Module.finrank ℝ (Space n)) ((gauge (center A 0) ω.1)⁻¹)-
      LD.primitive (Module.finrank ℝ (Space n)) ((gauge (center B 0) ω.1)⁻¹)| ∂σ n at he
  rw [center_id,center_id,show Module.finrank ℝ (Space n)=n from finrank_euclideanSpace_fin,
    common_area ha.compact hb.compact] at he
  simpa only [LD.primitive,←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),
    integral_div,power,reach] using he

theorem rate_int (hk : PR.Solid K) (hz : 0∈interior K) (hf : MemLp F 2 (σ n)) :
    Integrable (fun ω => power K ω*F ω) (σ n) := by
  have h : Near K (fun _ => K) := by simp [Near]
  obtain ⟨_,_,hb⟩ := OR.bound_power hk (fun _ => hk) h (Eventually.of_forall fun _ => hz)
  obtain ⟨j,hj⟩ := hb.exists
  exact OR.power_times hk hz hf hj

theorem move_int (hk : PR.Solid K) (hz : 0∈interior K) (β : ℝ) (x : Space n) :
    Integrable (fun ω => power K ω*(β+nu K 0 ω x)) (σ n) := by
  refine (LD.correction_int (prof hk hz) β x).congr (Eventually.of_forall fun ω => ?_)
  change LD.correction (prof hk hz) β x ω = power K ω*(β+nu K 0 ω x)
  rw [nu,dif_pos (show PR.Solid K ∧ 0∈interior K from ⟨hk,hz⟩)]
  change ((gauge (center K 0) ω.1)⁻¹)^Module.finrank ℝ (Space n)*
      (LD.normal (prof hk hz) ω x+β)=_
  rw [center_id,show Module.finrank ℝ (Space n)=n from finrank_euclideanSpace_fin,add_comm]
  rfl
end Planar.QC
