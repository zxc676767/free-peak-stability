import QCChart
import PCCharts
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QE
open PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NJ OQ OX
variable {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {d l a₀ b₀ : ℕ → ℝ} {E : ℝ} {R₀ : ℕ → Trial m}
  {F : Dir (m+2) → ℝ}

theorem axis_bound (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) {b : ℝ}
    (hbp : 0<b) (hbl : b<QC.best Y F/(volRadius Y)^(m+2))
    (hr : Recovery Y 0 2 F E d R₀) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (h₁ : ∀ j, l (p j)<1)
    (hG : ∀ j, ∀ y≥0, level (G (p j)) y=T s y • OQ.mid (R₀ (p j)).A (R₀ (p j)).B +
      l (p j) • ((2:ℝ) • (R₀ (p j)).B))
    (ha : ∀ j, a₀ j∈Ioo (1:ℝ) 2) (hb : ∀ j, b₀ j∈Ioo (3:ℝ) 4)
    (z : ℕ → Space (m+2)) :
    ∀ᶠ j in atTop, b*PC.window s*(l (p j)*d (p j)) <
      delta (chart (level (G (p j)) (a₀ j)) (z j)) (chart (level (G (p j)) (b₀ j)) (z j)) := by
  let C : (ℕ → ℝ) → ℕ → Set (Space (m+2)) :=
    fun t j => sectionAt s (l (p j)) (t j) (G (p j))
  let U := fun j => (R₀ (p j)).A
  let H := fun j => (R₀ (p j)).B
  let D := fun j => l (p j)*separation s (l (p j)) (a₀ j) (b₀ j)*d (p j)
  have hA (j) := zero_lt_one.trans (ha j).1
  have hB (j) := (by norm_num : (0:ℝ)<3).trans (hb j).1
  have he (j) := (ha j).2.trans ((by norm_num : (2:ℝ)<3).trans (hb j).1)
  have hS (j) := separation_bounds s (hl _) (h₁ j) (ha j) (hb j)
  have hD (j) : 0<D j := mul_pos (mul_pos (hl _) ((window_pos s).trans_le (hS j).1)) (hd _)
  have hD' : Tendsto D atTop (𝓝 0) := by
    have hw := (((hl'.comp hp).mul_const (T s 4/(T s 1)^2)).mul (hd'.comp hp))
    rw [zero_mul,zero_mul] at hw
    exact squeeze_zero (fun j => (hD j).le) (fun j =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS j).2 (hl _).le) (hd _).le) hw
  have ha' : Near Y U := (show Tendsto _ _ _ from hr.nearA).comp hp
  have hb' : Near Y H := (show Tendsto _ _ _ from hr.nearB).comp hp
  have hc (t : ℕ → ℝ) (ht : ∀ j, 0<t j) : (∀ j, PR.Solid (C t j)) ∧ Near Y (C t) ∧
      Tendsto (fun j => error 2 (C t j) (C b₀ j) (C a₀ j) 0 (D j) F) atTop (𝓝 0) := by
    let v := fun j => phase s (l (p j)) (t j)
    have hv (j) : v j∈Ioo (0:ℝ) 1 := phase_in s (hl _) (ht _)
    have hv' (j) := Ioo_subset_Icc_self (hv j)
    have hU (j) : PR.Solid (U j) := (R₀ _).G.H.left
    have hH (j) : PR.Solid (H j) := (R₀ _).G.H.right
    have hh : C t=fun j => ON.segment (U j) (H j) (v j) :=
      funext fun j => sections (R₀ _) (hl _) (hG j) (ht j)
    rw [hh]
    refine ⟨fun j => OQ.stable (hU j) (hH j) (hv' j),
      ha'.interval hb' hk hU hH hv',?_⟩
    have hm := uniform_parameters (W:=fun j x =>
      error 2 (ON.segment (R₀ j).A (R₀ j).B x) (R₀ j).A (R₀ j).B 0 (d j) F)
      hr.trace hp hv
    exact hm.congr' (Eventually.of_forall fun j =>
      (two_error (R₀ (p j)) (hl _) (hG j) (hA j) (he j) _ _).symm)
  obtain ⟨hU,hU',hT⟩ := hc a₀ hA
  obtain ⟨hH,hH',hT'⟩ := hc b₀ hB
  let Z := fun (t : ℕ → ℝ) j => (T s (t j)+2*l (p j))⁻¹ • z j
  have hM : QC.Motion Y (C a₀) (C b₀) D F :=
    ⟨by omega,hk,hz,hU,hH,hU',hH',hD,hD',hf,hT,hT'⟩
  filter_upwards [hM.chart_lower hbl] with j hj
  have hlower := hj (Z a₀ j) (Z b₀ j)
  have hh (t : ℕ → ℝ) (ht : 0<t j) :
      chart (C t j) (Z t j)=chart (level (G (p j)) (t j)) (z j) := by
    have ht' := T_pos s ht
    have hq := hl (p j)
    have h₂ := OQ.stable (R₀ (p j)).G.H.left (R₀ (p j)).G.H.right
      (show (1/2:ℝ)∈Icc 0 1 by constructor <;> norm_num)
    have h₃ := OQ.solid_scaled (R₀ (p j)).G.H.right (by norm_num : (0:ℝ)<2)
    have h₄ : PR.Solid (level (G (p j)) (t j)) := by
      rw [hG j _ ht.le]
      exact ON.solid_mix h₂ h₃ _ hq
    exact scaled_chart (by omega) h₄ (inv_pos.mpr (by positivity)) _
  rw [hh a₀ (hA j),hh b₀ (hB j)] at hlower
  apply lt_of_le_of_lt _ hlower
  rw [mul_assoc b, mul_left_comm (PC.window s)]
  unfold D
  rw [mul_assoc (l (p j))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hS j).1 (hd _).le) (hl _).le) hbp.le
end Planar.QE
