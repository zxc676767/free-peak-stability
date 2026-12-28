import PABand

noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PA
open Dimension NP NJ KY LD LY OD
open JS LU JGTV ND Ref LK LP NA
variable {K : Profile₂} {G : ℕ → Profile₂}
  {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}
  {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}
  {A B : Set (Space 2)} {ε δ q C : ℝ}


variable {a b : ℕ → Dual 2 → ℝ} {V : Dual 2 → ℝ}
  {l d Δ : ℕ → ℝ} {l₀ d₀ : ℝ}

def width (δ C q : ℝ) := δ * (C * (1+q⁻¹))

theorem width_nn (hd : 0 < δ) (hc : 0 < C) (hq : 0 < q) : 0 ≤ width δ C q := by
  unfold width
  positivity

private theorem abs_mix {t r : ℝ} (hq : 0 < q) (ha : |t| ≤ C) (hb : |r| ≤ C) :
    |t+r/q| ≤ C*(1+q⁻¹) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hq,mul_add,mul_one,← div_eq_mul_inv]
  exact add_le_add ha (div_le_div_of_nonneg_right hb hq.le)

/-- Both coefficients remain bounded even though their sum at height q has a pole. -/
theorem scalar_control (hl : Tendsto l atTop (𝓝 l₀)) (hd : Tendsto d atTop (𝓝 d₀)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ D ≥ C, ∀ q : ℝ, 0 < q →
      |l j+d j/q| ≤ D*(1+q⁻¹) := by
  refine ⟨max |l₀| |d₀|+1,by positivity,?_⟩
  filter_upwards [hl.abs.eventually_lt_const (lt_add_one _),
    hd.abs.eventually_lt_const (lt_add_one _)] with j ha hb
  intro D hD q hq
  exact abs_mix hq (ha.le.trans ((add_le_add_right (le_max_left _ _) _).trans hD))
    (hb.le.trans ((add_le_add_right (le_max_right _ _) _).trans hD))

theorem blend_control (hg : closeTo K G) (ha : Sweep a U) (hb : Sweep b V)
    (hd : ∀ j, 0 < Δ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ D ≥ C, ∀ q : ℝ, 0 < q →
      Band (G j) (width (Δ j) D q) (OD.slice (G j) (Δ j) (fun p => a j p+b j p/q)) := by
  obtain ⟨S,hS,hs⟩ := polar_compact hg
  obtain ⟨A,hA,hu⟩ := compact_bound ha.2.2 S hS
  obtain ⟨B,hB,hv⟩ := compact_bound hb.2.2 S hS
  refine ⟨max A B,by positivity,?_⟩
  filter_upwards [hs,hu,hv] with j hj hu' hv'
  intro D hD q hq
  apply band_slice (width_nn (hd j) ((lt_max_of_lt_left hA).trans_le hD) hq)
  · intro p r hr
    rw [ha.2.1 _ _ _ hr,hb.2.1 _ _ _ hr]
    ring
  intro p hp
  rw [abs_mul,abs_of_pos (hd j)]
  exact mul_le_mul_of_nonneg_left (abs_mix hq
    ((hu' p (hj hp)).trans ((le_max_left _ _).trans hD))
    ((hv' p (hj hp)).trans ((le_max_right _ _).trans hD))) (hd j).le

theorem raw_control (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    (hc : ∀ j, PR.Solid (middle F m o u v j)) :
    let G := fun j => reference hk hz (hc j)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ D ≥ C, ∀ y : ℝ, 0 < y →
      Band (G j) (width (rate s F j) D (T s y+offsetF s u v (F j)))
        (positioned s u v (F j) (m j) (o j) (b₀ j) z y) := by
  intro G
  have ha := (feet hs h hl hk hz hc).1
  obtain ⟨hf,_,h₁,h₂,hδ,_,_,hg,_,ht⟩ := hl
  let X j := LU.normalized (F j) u (m j) (o j)
  let Y j := LU.normalized (F j) v (m j) (o j)
  let Z j := shiftAt s u v (offsetF s u v (F j))
  let b j p := Z j * pairChange (X j) (Y j) (b₀ j) (rate s F j) p
  have hv : Tendsto Z atTop (𝓝 (shiftAt s u v 0)) := by
    have hu := (offset_limit (by decide) hs h).comp hf
    exact (((hu.const_add (T s u)).const_mul 2).mul
      (hu.const_add (T s v))).div_const (T s v-T s u)
  have hb : Sweep b (fun p => shiftAt s u v 0*U p) := by
    refine ⟨?_,?_,?_⟩
    · intro j
      have hX := sup_cont (h₁ j).compact
      have hY := sup_cont (h₂ j).compact
      unfold b pairChange X Y
      fun_prop
    · intro j p r hr
      unfold b
      rw [OC.pair_smul (h₁ j) (h₂ j) p hr,mul_left_comm]
    intro l hl x y hx
    exact (hv.comp hl.tendsto_atTop).mul (ht l hl x y hx)
  have hh : closeTo (prof hk hz) G := reference_close hk hz hc hg
  obtain ⟨C,hC,hb'⟩ := blend_control (Δ:=rate s F) hh ha hb hδ
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
  refine ⟨C,hC,?_⟩
  filter_upwards [LV.interior_capture hk.compact hk.nonempty hc hg
    (isCompact_closedBall _ _) hr',hf.eventually (near_data 2 s),
    hf.eventually (near_cross (by decide) hs h),hb'] with j hj hi hp hj'
  intro D hD y hy
  have hn := mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds z hr) hj)
  have he : (fun p => wall s u v F m o b₀ j p+b j p/(T s y+offsetF s u v (F j))) =
      (fun p => (2*weight s u v (offsetF s u v (F j)) y-1) *
        pairChange (X j) (Y j) (b₀ j) (rate s F j) p) := by
    funext p
    rw [split_weight h hy hp.2.1]
    unfold wall OD.read b Z X Y angle leanAt
    ring
  have hw := hj' D hD _ (add_pos_of_pos_of_nonneg (T_pos s hy) hp.2.1)
  rw [he] at hw
  rw [← exact_level hi.1 h hp.1 hp.2.1 _ _ _ hy,
    actual_slice (h₁ j) (h₂ j) (hc j) hn (hδ j)]
  unfold G reference at hw ⊢
  rw [dif_pos hn] at hw ⊢
  exact hw

end Planar.PA
