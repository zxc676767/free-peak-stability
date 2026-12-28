import IBGWeighted
import IACSpatialResult
import IACGauge
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IBG
open Dimension NP NJ IBF
variable {n : ℕ} {A B K : Set (Space n)} {p x y : Space n}
  {a b t u : ℝ} {ℓ : Dual n} {ω : Dir n}
variable {ε δ : ℝ}

open KY OP IAC
variable {D : Dual n → ℝ} {w : Dir n → ℝ}
variable {S : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}

def edge (K : Set (Space n)) (p : Space n) (D : Dual n → ℝ) (ω : Dir n) :=
  field K D ω * IBF.xi K p ω

theorem edge_square [Nontrivial (Space n)] (hk : PR.Solid K) (hi : 0∈interior K)
    (hp : p∈K) (hc : Continuous D) : MemLp (edge K p D) 2 (σ n) := by
  have hf := field_square hk hi hc
  have hm : AEStronglyMeasurable (edge K p D) (σ n) :=
    hf.1.mul (xi_measurable hk hi hp).aestronglyMeasurable
  refine hf.mono hm (Eventually.of_forall fun ω => ?_)
  have hs := xi_range hk hi p ω
  rw [edge,norm_mul,Real.norm_eq_abs (IBF.xi _ _ _),abs_of_nonneg hs.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hs.2

theorem field_limit [Nontrivial (Space n)] (hk : PR.Solid K) (hi : 0∈interior K)
    (hp : p∈K) (hc : Continuous D) (hw : Integrable w (σ n)) :
    Tendsto (fun ε => ∫ ω, |w ω * spatial_field K p D (smooth K p ε) ω -
      w ω * edge K p D ω| ∂σ n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨M,hM⟩ := (bodyPolar_compact hi).exists_bound_of_continuousOn hc.continuousOn
  have hb := field_bound (D:=D) hk hi (A:=M) (fun m hm => by
    rw [←Real.norm_eq_abs]; exact hM m hm)
  have hw' := hw.bdd_mul' (field_square hk hi hc).1
    (c:=M) (by simpa only [Real.norm_eq_abs] using hb)
  have h := weighted hk hi hp hw'
  refine h.congr' (Eventually.of_forall fun ε => ?_)
  apply integral_congr_ae
  filter_upwards with ω
  change |field K D ω * w ω * approx K p ε ω - field K D ω * w ω * IBF.xi K p ω| =
    |w ω * (field K D ω * approx K p ε ω) - w ω * (field K D ω * IBF.xi K p ω)|
  rw [mul_comm (field K D ω) (w ω),mul_assoc,mul_assoc]

theorem radial_limit [Nontrivial (Space n)] (hk : PR.Solid K) (hi : 0∈interior K)
    (hp : p∈K) (hc : Continuous D) :
    Tendsto (fun ε => ∫ ω, |OT.radial K ω * spatial_field K p D (smooth K p ε) ω -
      OT.radial K ω * edge K p D ω| ∂σ n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hr : Continuous (OT.radial K) := LD.rep_cont (chart hk hi)
  exact field_limit hk hi hp hc (hr.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

theorem power_limit [Nontrivial (Space n)] (hn : 0<n) (hk : PR.Solid K)
    (hi : 0∈interior K) (hp : p∈K) (hc : Continuous D) :
    Tendsto (fun ε => ∫ ω, |(n:ℝ)*power K ω * spatial_field K p D (smooth K p ε) ω -
      (n:ℝ)*power K ω * edge K p D ω| ∂σ n) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  field_limit hk hi hp hc ((power_mass hn hk hi).1.const_mul (n:ℝ))

open OQ
def trial (S : ℕ → Set (Space n)) (Z : ℕ → Space n) (d : ℕ → ℝ)
    (D : Dual n → ℝ) (K : Set (Space n)) (p : Space n) (ε : ℝ) (j : ℕ) :=
  spatial (S j) (Z j) (d j) D (smooth K p ε)

/-- Direct application to the untrimmed spatial construction. -/
theorem fixed [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K) (hp : p∈K)
    (hs : ∀ᶠ j in atTop, PR.Solid (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hZ : Tendsto Z atTop (𝓝 p)) (hm : ∀ᶠ j in atTop, Z j∈S j)
    (hc : Continuous D) (hnD : ∀ m, D m≤0) (he : 0<ε) :
    let U := trial S Z d D K p ε
    (∀ᶠ j in atTop, PR.Solid (U j) ∧ 0∈interior (U j) ∧ Z j∈U j) ∧
    Near K U ∧
    Tendsto (fun j => ∫ ω, |(OT.radial (U j) ω-OT.radial (S j) ω)/d j-
      OT.radial K ω*spatial_field K p D (smooth K p ε) ω| ∂σ n) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ ω, |(power (U j) ω-power (S j) ω)/d j-
      (n:ℝ)*power K ω*spatial_field K p D (smooth K p ε) ω| ∂σ n) atTop (𝓝 0) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := smooth_data hk hp he
  exact spatial_result hn hk hi hs hS hd ht hZ hm hc hnD h₁ h₂ h₃ h₄

end Planar.IBG
