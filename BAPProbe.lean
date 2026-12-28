import BAPSection
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension Ref XT ICZ YH
variable {n : ℕ} {F : Set (Space n)} {e : NI.Chart n}
  {A K U W : Set (Space (n+1))} {a b c t d s z : ℝ}

open Metric
variable {P : Set (Space (n+1))} {p z₀ : Space (n+1)} {D R : ℕ → ℝ}
  {Z : ℕ → Space (n+1)} {u : ℝ}

def signedArea (e : NI.Chart n) (F : Set (Space n)) (z : ℝ)
    (p z₀ : Space (n+1)) := volume.real F/z*((e p).1-(e z₀).1)

/-- Signed mass on every contracted window for genuine Minkowski sections,
in a moving free-peak comparator frame. -/
theorem model_probe
    (he : Jacobian e z) (hz' : 0<z) (hf : IsCompact F) (hv : Convex ℝ F)
    (hz : 0∈F) (ha : 0<a)
    (hk : IsCompact K) (hk' : ∀ x∈K, (e x).1≤0)
    (hg : window e F a ⊆ interior (planarZone e K))
    (hp : IsCompact P) (hp₀ : p∈P) (hp' : ∀ x∈P, (e x).1≤(e p).1)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0)) (hZ : Tendsto Z atTop (𝓝 z₀))
    (hu : 0<u) (hR : Tendsto R atTop (𝓝 u)) (ht : t∈Ioc (0:ℝ) 1) :
    Tendsto (fun j => probe (window e F a) K (pull K P u (D j) (R j) (Z j)) (D j) t)
      atTop (𝓝 (signedArea e F z p z₀*u⁻¹*t^n)) := by
  have ho : ∀ x∈window e F a, x∈K ↔ (e x).1≤0 :=
    fun x hx => ⟨hk' x,interior_subset (hg hx)⟩
  have hq := in_zone (window_props hf hv hz ha e).1 hg hD hR hu hZ p
  have h₁ := (((continuous_fst.comp e.continuous).tendsto _).comp hZ).const_sub (e p).1
  have h₂ := h₁.div hR hu.ne'
  have h₃ := (hD.mul h₁).div hR hu.ne'
  rw [zero_mul,zero_div] at h₃
  have h₄ := (h₂.const_mul (volume.real F/z)).mul_const (t^n)
  simp only [Function.comp_apply,Pi.div_apply] at h₃ h₄
  rw [show volume.real F/z*(((e p).1-(e z₀).1)/u)*t^n =
    signedArea e F z p z₀*u⁻¹*t^n by unfold signedArea;ring] at h₄
  refine h₄.congr' ?_
  have hm := mul_pos ht.1 ha
  filter_upwards [hq,hR.eventually_const_lt hu,h₃.eventually_const_lt (neg_neg_of_pos hm),
    h₃.eventually_lt_const hm] with j hj hr hl hh
  have hi := exact_pull (z₀:=Z j) hk' hp₀ hp' hu (hd j) hr
  simp only [Pi.div_apply] at hl hh
  rw [probe_window he hz' hf hv hz ha ht ⟨hl.le,hh.le⟩ hk ho
    (pull_compact hk hp _ _ hr _) (fun x hx => hi x (hj x hx))]
  have h := hd j
  field_simp
  ring


end Planar.BAP
