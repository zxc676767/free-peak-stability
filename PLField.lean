import PLLocalize
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PL
open PK JD Dimension NP NJ LD LY JS LU JGTV ND Ref LK LP NA OD PI
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}
variable {l₀ : JD.Test Z} {B L : ℝ → ℝ} {a c : ℝ}
variable {A C : Set (Dual 2)} {p : Dual 2}

variable {φ : Space 2 → ℝ}

theorem field_int (hs : 0<1+((2:ℕ):ℝ)*s) (K : Profile₂) (x : Space 2) (l₀ : JD.Test Z)
    (hc : Continuous φ) :
    Integrable (fun ω => excess s K x l₀ ω*((K.r ω)^2 * φ (PJ.location K ω))) (σ 2) := by
  have hi : Integrable (fun ω => (K.r ω)^2*φ (PJ.location K ω)) (σ 2) :=
    PI.slope_int K (b:=fun _ => φ) (hc.comp continuous_snd)
  simp only [excess,sub_mul,mul_assoc ((1+2*s)/2)]
  exact ((moment_int hs l₀ hi).const_mul _).sub (hi.const_mul _)

theorem local_field (hp : PK.Polar s K x l₀) (hs : 0<1+((2:ℕ):ℝ)*s)
    (ha : MeasurableSet A) (hc : IsClosed C) (hd : Disjoint C A)
    (hf : Continuous φ) (hg : ConcaveOn ℝ univ φ)
    (hx : 0≤φ x ∨ ∀ p : Dual 2, p x=supVal K.body p → p∈C) :
    (∫ ω in normal K ⁻¹' A, excess s K x l₀ ω*((K.r ω)^2 * φ (PJ.location K ω)) ∂σ 2) ≤ 0 := by
  apply localize K ha hc hd (field_int hs K x l₀ hf)
  intro f hcont hb he
  have hn (p) : 0≤extension K f p := mul_nonneg (support_nn K p) (hb _).1
  let b := fun p y => extension K f p*φ y
  have hw : PE.Sweep (fun _ => b) b := by
    apply PE.Sweep.fixed
    · exact ((extension_cont K hcont hb).comp continuous_fst).mul (hf.comp continuous_snd)
    · intro p r hr y
      unfold b
      rw [extension_hom K f p r hr,mul_assoc]
    exact fun p => hg.smul (hn p)
  have hx' : ∀ p : Dual 2, p x=supVal K.body p → 0≤b p x := by
    intro p hpx
    rcases hx with ha|ha
    · exact mul_nonneg (hn p) ha
    by_cases hz : p=0
    · simp [b,extension,hz,support_zero]
    have ht := inv_pos.mpr (pos_support K hz)
    have hmem : (supVal K.body p)⁻¹ • p ∈ C := by
      apply ha
      rw [OC.sup_smul (solid K) p ht,ContinuousLinearMap.smul_apply,smul_eq_mul,hpx]
    have hf' : f ((supVal K.body p)⁻¹ • p)=0 := he hmem
    simp [b,extension,hf']
  apply le_trans _ (hp.all hs hw hx')
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [extension_at K f] with ω hv
  simp only [PI.slope,PE.traceAt,b,hv,PJ.location]
  ring
end Planar.PL
