import QEResult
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

theorem pair_limit (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2)))
    (hr : Recovery Y 0 2 F E d R₀) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (h₁ : ∀ j, l (p j)<1)
    (hG : ∀ j, ∀ y≥0, level (G (p j)) y=T s y • OQ.mid (R₀ (p j)).A (R₀ (p j)).B +
      l (p j) • ((2:ℝ) • (R₀ (p j)).B))
    (ha : ∀ j, a₀ j∈Ioo (1:ℝ) 2) (hb : ∀ j, b₀ j∈Ioo (3:ℝ) 4)
    :
    let C := fun (t : ℕ → ℝ) j => sectionAt s (l (p j)) (t j) (G (p j))
    let D := fun j => l (p j)*separation s (l (p j)) (a₀ j) (b₀ j)*d (p j)
    QC.Motion Y (C a₀) (C b₀) D F := by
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

  have hM : QC.Motion Y (C a₀) (C b₀) D F :=
    ⟨by omega,hk,hz,hU,hH,hU',hH',hD,hD',hf,hT,hT'⟩
  exact hM

theorem best_pos (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hi : PC.Nonaffine Y F)
    (hr : Recovery Y 0 2 F E d R₀) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R₀ j).A (R₀ j).B + l j • ((2:ℝ) • (R₀ j).B)) :
    0<QC.best Y F := by
  obtain ⟨p,hp,h₁⟩ := extraction_of_frequently_atTop
    ((hl'.eventually_lt_const zero_lt_one).and hG).frequently
  have hM := pair_limit (G:=G) (a₀:=fun _ => 3/2) (b₀:=fun _ => 7/2)
    hk hz hf hr hd hd' hl hl' hp.tendsto_atTop (fun j => (h₁ j).1)
    (fun j => (h₁ j).2.2) (by intro; norm_num) (by intro; norm_num)
  exact (QC.Motion.positive hM).mpr hi
theorem uniform_recovery (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hi : PC.Nonaffine Y F)
    (hr : Recovery Y 0 2 F E d R₀) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R₀ j).A (R₀ j).B + l j • ((2:ℝ) • (R₀ j).B)) :
    ∃ b : ℝ, 0<b ∧ 0<probe (m+2) s * (b*PC.window s) ∧
    ∀ᶠ j in atTop, ∀ g : Space (m+2) → ℝ, Law s g → BL.mean g = Center.mu (m+2) s →
      probe (m+2) s * (b*PC.window s)*(l j*d j) ≤ BL.tv (G j) g := by
  have hp := best_pos hk hz hf hi hr hd hd' hl hl' hG
  have hv := vol_pos hk
  have hvr : 0<volRadius Y := by unfold volRadius; positivity
  obtain ⟨b,hb,he⟩ := exists_between (div_pos hp (pow_pos hvr (m+2)))
  refine ⟨b,hb,mul_pos (probe_pos (by omega) hs) (mul_pos hb (window_pos s)),?_⟩
  filter_upwards [lower hk hz hf hb he hr hd hd' hl hl' hs hG] with j hj
  intro g hg hm
  exact hj.trans (FP.upper hg hm)

end Planar.QE
