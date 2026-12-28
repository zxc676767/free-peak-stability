import OQPositive

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

variable {F G : ℕ → Set (Space n)} {τ : ℕ → ℝ}

theorem Near.interval (h : Near K U) (h' : Near K V)
    (hk : PR.Solid K) (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j))
    (ht : ∀ j, τ j∈Icc (0:ℝ) 1) :
    Near K (fun j => ON.segment (U j) (V j) (τ j)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Tendsto.eventually_lt_const (half_pos he) h,
    Tendsto.eventually_lt_const (half_pos he) h'] with j hj hm
  have hl := segment_dist hk hk (hu j) (hv j) (ht j) hj hm
  rw [mix_self hk (ht j)] at hl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  exact hl.trans_lt (half_lt_self he)

/-- For relatively compact decompositions of the normalized support change,
both variations converge at arbitrary moving interior parameters. -/
theorem variation_limit (hk : PR.Solid K) (hc : PR.Solid C) (hd : PR.Solid D)
    (ha : ∀ j, PR.Solid (U j)) (hb : ∀ j, PR.Solid (V j))
    (hf : ∀ j, PR.Solid (F j)) (hg : ∀ j, PR.Solid (G j))
    (hU : Near K U) (hV : Near K V) (hF : Near C F) (hG : Near D G)
    (hδ : ∀ j, 0<δ j) (he : ∀ j, Diff (U j) (V j) (F j) (G j) (δ j))
    (ht : ∀ j, τ j∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => (path (U j) (V j)).derivative.eval (τ j)/δ j) atTop
      (𝓝 (linear K C D)) ∧
    Tendsto (fun j => (path (U j) (V j)).derivative.derivative.eval (τ j)/δ j^2) atTop
      (𝓝 (quadratic K C D)) := by
  have hi : (1/2:ℝ)∈Icc 0 1 := by constructor <;> norm_num
  have hr := hU.interval hV hk ha hb (fun j => Ioo_subset_Icc_self (ht j))
  have hc' := fun j => stable (ha j) (hb j) (Ioo_subset_Icc_self (ht j))
  have h₁ := path_jet hk hc hc' hf hr hF (fun _ => 0) 0 tendsto_const_nhds
  have h₂ := path_jet hk hd hc' hg hr hG (fun _ => 0) 0 tendsto_const_nhds
  have h₃ := path_jet hk (middle hc hd) hc' (fun j => middle (hf j) (hg j)) hr
    (hF.mix hG hc hd hf hg hi) (fun _ => 0) 0 tendsto_const_nhds
  have hu := h₂.2.1.sub h₁.2.1
  have hv := ((h₂.2.2.add h₁.2.2).sub (h₃.2.2.const_mul 2)).const_mul 2
  have hm (j) := variation (ha j) (hb j) (hf j) (hg j) (he j) (hδ j) (ht j)
  exact ⟨hu.congr fun j => (hm j).1,hv.congr fun j => (hm j).2⟩

theorem flat (ha : PR.Solid A) (hb : PR.Solid B)
    (hu : volume.real A=1) (hv : volume.real B=1) :
    ∃ r∈Ioo (0:ℝ) 1, (path A B).derivative.eval r=0 := by
  have h₁ := start ha hb
  have h₂ := value ha hb (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  rw [right ha] at h₂
  exact exists_hasDerivAt_eq_zero zero_lt_one (path A B).continuous.continuousOn
    (h₁.trans (hu.trans (hv.symm.trans h₂.symm))) (fun x _ => (path A B).hasDerivAt x)

theorem bend (ha : PR.Solid A) (hb : PR.Solid B)
    (hu : volume.real A=1) (hv : volume.real B=1) (ht : t∈Ioo (0:ℝ) 1) (a : ℝ) :
    ∃ r∈Ioo (0:ℝ) 1, (volume.real (ON.segment A B t)-1)/a^2=
      -(t*(1-t)/2)*((path A B).derivative.derivative.eval r/a^2) := by
  obtain ⟨r,hr,he⟩ := ON.rolle (f:=(path A B).eval) (f₁:=(path A B).derivative.eval)
    (f₂:=(path A B).derivative.derivative.eval) ht
    (fun s _ => (path A B).hasDerivAt s) (fun s _ => (path A B).derivative.hasDerivAt s)
  refine ⟨r,hr,?_⟩
  rw [chord,start ha hb,value ha hb (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩),
    right ha,hu,hv] at he
  rw [←value ha hb (Ioo_subset_Icc_self ht),he]
  ring

end Planar.OQ
