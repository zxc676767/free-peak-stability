import PEBase
import LDMove
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PE
open Dimension NP NJ KY LD LY OD
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M R t : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ}
  {U V : Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

theorem Sweep.fixed (hc : Continuous (Function.uncurry U))
    (hh : ∀ p, ∀ r : ℝ, 0<r → ∀ x, U (r • p) x=r*U p x)
    (hf : ∀ p, ConcaveOn ℝ univ (U p)) : Sweep (fun _ => U) U :=
  ⟨fun _ => hc,fun _ => hh,fun _ => hf,
    fun _ _ _ _ _ _ hp hx => (hc.tendsto _).comp (hp.prodMk_nhds hx)⟩

theorem Sweep.lift {a : ℕ → Dual 2 → ℝ} {W : Dual 2 → ℝ} (h : OD.Sweep a W) :
    Sweep (fun j p _ => a j p) (fun p _ => W p) :=
  ⟨fun j => (h.1 j).comp continuous_fst,fun j p r hr _ => h.2.1 j p r hr,
    fun _ _ => concaveOn_const _ convex_univ,fun l hl _ _ _ _ hp _ => h.2.2 l hl _ _ hp⟩

theorem Sweep.restrict (h : Sweep b U) {l : ℕ → ℕ} (hl : StrictMono l) :
    Sweep (b ∘ l) U :=
  ⟨fun _ => h.cont _,fun _ => h.hom _,fun _ => h.conc _,
    fun k hk _ _ _ _ hp hx => h.moves (l ∘ k) (hl.comp hk) hp hx⟩

theorem Sweep.trace (h : Sweep b U) (K : Profile₂) :
    TraceLimit K b (fun ω => U (normal K ω) (K.r ω • ω.1)) :=
  Eventually.of_forall fun _ _ _ hp hx => h.moves id strictMono_id hp hx

theorem Sweep.compact_bound (h : Sweep b U) {S : Set (Dual 2)} {D : Set (Space 2)}
    (hs : IsCompact S) (hd : IsCompact D) :
    ∃ M>0, ∀ᶠ j in atTop, ∀ p∈S, ∀ x∈D, |b j p x|≤M := by
  by_contra hh
  have he (n : ℕ) : ∃ᶠ j in atTop, ∃ p∈S, ∃ x∈D, (n:ℝ)+1 < |b j p x| := by
    by_contra hne
    apply hh
    refine ⟨(n:ℝ)+1,by positivity,?_⟩
    rw [not_frequently] at hne
    filter_upwards [hne] with j hj
    exact fun p hp x hx => le_of_not_gt (fun hg => hj ⟨p,hp,x,hx,hg⟩)
  obtain ⟨l,hl,hx⟩ := extraction_forall_of_frequently he
  choose p hp x hx hu using hx
  obtain ⟨q,_,k,hk,hq⟩ := hs.tendsto_subseq hp
  obtain ⟨y,_,m,hm,hy⟩ := hd.tendsto_subseq (x:=x ∘ k) (fun j => hx _)
  have ht := (h.moves _ ((hl.comp hk).comp hm) (hq.comp hm.tendsto_atTop) hy).abs
  have hn : Tendsto (fun j => (k (m j):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hk.comp hm).tendsto_atTop
  obtain ⟨j,h₁,h₂⟩ := ((ht.eventually_lt_const (lt_add_one |U q y|)).and
    (hn.eventually (eventually_ge_atTop |U q y|))).exists
  simp only [Function.comp_apply] at h₁
  linarith only [h₁,h₂,hu (k (m j))]

theorem Sweep.vary (h : Sweep b U) (hg : closeTo K G)
    (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0)) :
    ∃ M>0, ∃ R>0, ∀ᶠ j in atTop, ∃ J : Profile₂, J.body=slice (G j) (δ j) (b j) ∧
      Perturb (G j) J M (δ j) (b j) ∧ J.body ⊆ closedBall 0 R := by
  obtain ⟨S,hS,hs⟩ := polar_compact hg
  obtain ⟨r,hr,hb⟩ := close_bounded hg
  let R := 3*r
  have hR : 0<R := by unfold R; positivity
  obtain ⟨M,hM,hu⟩ := h.compact_bound hS (isCompact_closedBall 0 R)
  have hl := ht.mul_const M
  rw [zero_mul] at hl
  refine ⟨M,hM,R,hR,?_⟩
  filter_upwards [hs,hu,hb,hl.eventually_lt_const (by norm_num : (0:ℝ)<1/2)]
    with j h₁ h₂ h₃ h₄
  have h₅ : (G j).body ⊆ closedBall 0 (R/3) := by
    intro x hx
    rw [mem_closedBall_zero_iff,show R/3=r by unfold R; ring]
    exact h₃ _ hx
  exact cut (hd j) hM.le h₄ hR h₅ (h.cont j) (h.hom j) (h.conc j) (fun _ hp => h₂ _ (h₁ hp))

theorem Sweep.solid (h : Sweep b U) (hg : closeTo K G)
    (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ j in atTop, PR.Solid (slice (G j) (δ j) (b j)) := by
  obtain ⟨_,_,_,_,hv⟩ := h.vary hg hd ht
  filter_upwards [hv] with j hj
  obtain ⟨J,he,_⟩ := hj
  rw [← he]
  exact OD.solid J

end Planar.PE
