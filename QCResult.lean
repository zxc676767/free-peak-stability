import QCOpt
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QC
open Dimension ND NP NJ OP OQ BL HG
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ}

variable [Nontrivial (Space n)] {p : ℕ → ℕ} {B₀ : ℝ}

theorem Motion.minimizer (h : Motion K S H d F) : ∃ β x, best K F = cost K F β x := by
  let e := fun j : ℕ => 1/((j:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose k Z hk hz using fun j =>
    below (lt_add_of_pos_right (fit (S j) (H j) (d j)) (by unfold e; positivity : 0<e j))
  have ht := h.optimum.add he
  rw [add_zero] at ht
  have hv := tendsto_of_tendsto_of_tendsto_of_le_of_le h.optimum ht
    (fun j => fit_le (S j) (H j) (Z j) (h.scale j) (hk j)) (fun j => (hz j).le)
  obtain ⟨p,β,x,hp,_,_,hl⟩ := h.compact (Z:=Z) hk
    ((hv.eventually_lt_const (lt_add_one _)).mono fun _ hx => hx.le)
  exact ⟨β,x,tendsto_nhds_unique (hv.comp hp.tendsto_atTop) hl⟩

omit [Nontrivial (Space n)] in
theorem Motion.cost_pos (h : Motion K S H d F) (hi : PC.Nonaffine K F) (β : ℝ) (x : Space n) :
    0<cost K F β x := by
  have hn : ∀ ω, 0<power K ω := fun ω => pow_pos (ray h.body h.interior (dir_nz ω)).1 _
  have he : Integrable (fun ω => power K ω*|F ω-(β+nu K 0 ω x)|) (σ n) := by
    refine ((rate_int h.body h.interior h.square).sub (move_int h.body h.interior β x)).abs.congr ?_
    filter_upwards with ω
    simp only [Pi.sub_apply,←mul_sub,abs_mul,abs_of_pos (hn ω)]
  have hg : ∀ ω, 0≤power K ω*|F ω-(β+nu K 0 ω x)| :=
    fun ω => mul_nonneg (hn ω).le (abs_nonneg _)
  apply lt_of_le_of_ne (integral_nonneg hg)
  intro hh
  have ht := (integral_eq_zero_iff_of_nonneg hg he).mp hh.symm
  apply hi
  refine ⟨β,x,?_⟩
  filter_upwards [ht] with ω hω
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hω).resolve_left (hn ω).ne'))

theorem Motion.positive (h : Motion K S H d F) : 0<best K F ↔ PC.Nonaffine K F := by
  constructor
  · rintro hb ⟨b,x,hx⟩
    have he : cost K F b x=0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hx] with ω hω
      simp [hω]
    exact not_le_of_gt hb ((h.best_le b x).trans_eq he)
  intro hi
  obtain ⟨β,x,he⟩ := h.minimizer
  rw [he]
  exact h.cost_pos hi β x

theorem Motion.uniform (h : Motion K S H d F) (hb : B₀<best K F) :
    ∀ᶠ j in atTop, ∀ k : ℝ, 0<k → ∀ z, B₀*d j<delta (S j) (shell (H j) z k) := by
  filter_upwards [h.optimum.eventually_const_lt hb] with j hj k hk z
  exact (lt_div_iff₀ (h.scale j)).mp (hj.trans_le (fit_le _ _ z (h.scale j) hk))
end Planar.QC
