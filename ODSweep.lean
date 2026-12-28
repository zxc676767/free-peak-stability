import ODCut
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}
variable {X Y : ℕ → Set (Space 2)} {U : Dual 2 → ℝ} {a : ℕ → Dual 2 → ℝ}

def Sweep (a : ℕ → Dual 2 → ℝ) (U : Dual 2 → ℝ) : Prop :=
  (∀ j, Continuous (a j)) ∧ (∀ j p, ∀ r : ℝ, 0<r → a j (r • p)=r*a j p) ∧
    MovesTo a U

theorem compact_bound (h : MovesTo a U) : BoundedOnCompacts a := by
  intro S hs
  by_contra hh
  have he (n : ℕ) : ∃ᶠ j in atTop, ∃ p∈S, (n:ℝ)+1 < |a j p| := by
    by_contra hne
    apply hh
    refine ⟨(n:ℝ)+1,by positivity,?_⟩
    rw [not_frequently] at hne
    filter_upwards [hne] with j hj
    exact fun p hp => le_of_not_gt (fun hg => hj ⟨p,hp,hg⟩)
  obtain ⟨l,hl,hx⟩ := extraction_forall_of_frequently he
  choose x hx hu using hx
  obtain ⟨y,_,k,hk,hy⟩ := hs.tendsto_subseq hx
  have ht := (h (l ∘ k) (hl.comp hk) _ _ hy).abs
  have hn : Tendsto (fun j => (k j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop
  obtain ⟨j,h₁,h₂⟩ := ((ht.eventually_lt_const (lt_add_one |U y|)).and
    (hn.eventually (eventually_ge_atTop |U y|))).exists
  simp only [Function.comp_apply] at h₁
  linarith only [h₁,h₂,hu (k j)]

theorem Sweep.vary (h : Sweep a U) (hg : closeTo K G)
    (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0)) :
    ∃ M>0, ∀ᶠ j in atTop, ∃ J : Profile₂, J.body=slice (G j) (δ j) (a j) ∧
      Perturb (G j) J M (δ j) (fun p _ => a j p) := by
  obtain ⟨S,hS,hs⟩ := polar_compact hg
  obtain ⟨M,hM,hu⟩ := compact_bound h.2.2 S hS
  have hl := ht.mul_const M
  rw [zero_mul] at hl
  refine ⟨M,hM,?_⟩
  filter_upwards [hs,hu,hl.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with j h₁ h₂ h₃
  exact cut (hd j) hM.le h₃ (h.1 j) (h.2.1 j) (fun _ hp => h₂ _ (h₁ hp))

end Planar.OD
