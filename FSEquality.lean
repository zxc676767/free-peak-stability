import FSAsym
import FSSharp
import FSOptimal

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

variable {δ η r : ℝ} {f g : Space 1 → ℝ}
open V.Free

variable {F : ℕ → Space 1 → ℝ} (X : ∀ i, Chart s (F i))
variable (he : Tendsto (fun i => V.errorV s (F i)) atTop (𝓝[>] 0))
include X he

/-- Asymptotic equality forces concentration at the top in every choice of arm coordinates. -/
theorem necessary
    (hd : Tendsto (fun i => FP.dist s (F i)/V.errorV s (F i)) atTop (𝓝 ((1+s)/2)))
    (hδ : 0 < δ) :
    Tendsto (fun i => (X i).tailCost δ / V.errorV s (F i)) atTop (𝓝 0) := by
  obtain ⟨r,hr,ht⟩ := rates_upper X he hδ
  have hu := (((rates X he).2.2.sub hd).div_const r)
  rw [sub_self,zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [he.eventually self_mem_nhdsWithin] with i hi
    exact div_nonneg ((X i).tail_pos δ) (show 0 < V.errorV s (F i) from hi).le
  filter_upwards [he.eventually self_mem_nhdsWithin,ht] with i hi ht'
  rw [le_div_iff₀ hr,div_mul_eq_mul_div,← sub_div,div_le_div_iff_of_pos_right
    (show 0 < V.errorV s (F i) from hi)]
  linarith only [ht']

theorem sufficient (ht : ∀ δ : ℝ, 0<δ →
    Tendsto (fun i => (X i).tailCost δ / V.errorV s (F i)) atTop (𝓝 0)) :
    Tendsto (fun i => FP.dist s (F i)/V.errorV s (F i)) atTop (𝓝 ((1+s)/2)) := by
  have hs := (X 0).hs
  have hr := (rates X he).2.2
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let b := ((1+s)/2-a)/(2*(1+s))
    have hb : 0 < b := div_pos (sub_pos.mpr ha) (by positivity)
    have hc : a < (1-2*b)*((1+s)/2) := by
      have h := div_mul_cancel₀ ((1+s)/2-a) (show 2*(1+s) ≠ 0 by positivity)
      unfold b
      linarith only [h,ha]
    obtain ⟨δ,hu,hd⟩ := ((rates_lower X he hb).and (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin)).exists
    have hv := (hr.const_mul (1-2*b)).sub ((ht δ hd).const_mul 2)
    rw [mul_zero,sub_zero] at hv
    filter_upwards [hu,hv.eventually (lt_mem_nhds hc),he.eventually self_mem_nhdsWithin]
      with i hi hi' hi''
    apply lt_of_lt_of_le hi'
    rw [← mul_div_assoc 2 ((X i).tailCost δ),← mul_div_assoc (1-2*b),← sub_div]
    exact div_le_div_of_nonneg_right hi (show 0 < V.errorV s (F i) from hi'').le
  intro b hb
  obtain ⟨r,hp,hu⟩ := rates_upper X he one_pos
  filter_upwards [hu,hr.eventually (gt_mem_nhds hb),he.eventually self_mem_nhdsWithin]
    with i hi hi' hi''
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    ((le_add_of_nonneg_right (mul_nonneg hp.le ((X i).tail_pos 1))).trans hi)
    (show 0 < V.errorV s (F i) from hi'').le) hi'

theorem equality_iff :
    Tendsto (fun i => FP.dist s (F i)/V.errorV s (F i)) atTop (𝓝 ((1+s)/2)) ↔
      ∀ δ : ℝ, 0<δ → Tendsto (fun i => (X i).tailCost δ / V.errorV s (F i)) atTop (𝓝 0) :=
  ⟨fun hd _ hδ => necessary X he hd hδ, sufficient X he⟩

end Planar.FS
