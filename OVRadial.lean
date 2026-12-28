import OVAbsorb
import OVTrace
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OV
open Dimension ND NP NJ OQ OR OP
variable {n : ℕ} {A B C K : Set (Space n)} {r R d D k ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ : ℕ → ℝ} {ω : Dir n} {F : Dir n → ℝ}


theorem normalize_deficit {E : ℕ → ℝ} (hd : ∀ j, 0<δ j)
    (he : ∀ᶠ j in atTop, E j ≤ D*(δ j)^2) :
    ∃ M>0, ∀ j, E j≤M*(δ j/2)^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨M,hM⟩ := ((finite_Iio N).image (fun j => E j/(δ j)^2)).bddAbove
  let b := max D (max 1 M)
  have hb : 0<b := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨4*b,by positivity,fun j => ?_⟩
  rw [show 4*b*(δ j/2)^2 = b*(δ j)^2 by ring]
  rcases le_or_gt N j with hj|hj
  · exact (hN j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hh : E j/(δ j)^2≤M := hM ⟨j,hj,rfl⟩
  exact (div_le_iff₀ (sq_pos_of_pos (hd j))).mp
    (hh.trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- The full radial increment uses denominator δ. The midpoint trace
in Aligned uses twice the half-step, hence the factor δ/2 in the result.
Only an eventual quadratic upper bound on the volume excess is needed. -/
theorem prepare (hn : 0<n) (hx : PR.Solid K) (hz : 0∈interior K) (hu : volume.real K=1)
    (hf : MemLp F 2 (σ n)) (hd : ∀ j, 0<δ j) (h₀ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ j, PR.Solid (U j)) (ht : ∀ j, PR.Solid (V j))
    (hs' : ∀ j, volume.real (U j)=1) (ht' : ∀ j, volume.real (V j)=1)
    (hS : Near K U) (hT : Near K V)
    (hl : Tendsto (fun j => radialError (U j) (V j) (halfway U V j) (δ j) F) atTop (𝓝 0))
    (hv : ∀ᶠ j in atTop, volume.real (halfway U V j)-1 ≤ D*(δ j)^2) :
    Aligned K U V (halfway U V) (fun j => δ j/2) F := by
  letI : NeZero n := ⟨hn.ne'⟩
  let C := halfway U V
  have hi : (1/2:ℝ)∈Icc 0 1 := by constructor <;> norm_num
  have hc (j) : PR.Solid (C j) := stable (hs j) (ht j) hi
  have hC : Near K C := hS.same hT hx hs ht hi
  have center {S : ℕ → Set (Space n)} (h : ∀ j, PR.Solid (S j)) (h' : Near K S) :
      ∀ᶠ j in atTop, (0:Space n)∈interior (S j) :=
    (MD.inside hx.compact hx.nonempty h h' isCompact_singleton (singleton_subset_iff.mpr hz)).mono
      fun _ hj => hj (mem_singleton _)
  have hp : ∀ᶠ j in atTop, Pair (U j) (V j) (C j) := by
    filter_upwards [center hs hS,center ht hT,center hc hC] with j hj hj' hj''
    exact ⟨hs j,ht j,hc j,hj,hj',hj'',(mid_segment _ _).symm⟩
  obtain ⟨M,hM,hM'⟩ := normalize_deficit (E:=fun j => volume.real (C j)-1) hd hv
  have hb := quadratic hn hx hz hs ht hc hs' ht' hS hT hC hp hM' hf hd hl
  have he := (trace_iff hx hz hS hT hC hp hf hd hb).mp hl
  refine ⟨hx,hz,hu,hs,ht,hs',ht',fun j => half_pos (hd j),?_,
    fun _ => (mid_segment _ _).symm,hS,hT,hC,hp,⟨M,hM,hM'⟩,hb,hf,?_⟩
  · simpa only [zero_div] using h₀.div_const 2
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] using he

theorem aligned_iff (hn : 0<n) (hx : PR.Solid K) (hz : 0∈interior K) (hu : volume.real K=1)
    (hf : MemLp F 2 (σ n)) (hd : ∀ j, 0<δ j) (h₀ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ j, PR.Solid (U j)) (ht : ∀ j, PR.Solid (V j))
    (hs' : ∀ j, volume.real (U j)=1) (ht' : ∀ j, volume.real (V j)=1)
    (hS : Near K U) (hT : Near K V) :
    Aligned K U V (halfway U V) (fun j => δ j/2) F ↔
      Tendsto (fun j => radialError (U j) (V j) (halfway U V j) (δ j) F) atTop (𝓝 0) ∧
      ∃ D>0, ∀ᶠ j in atTop, volume.real (halfway U V j)-1 ≤ D*(δ j)^2 := by
  letI : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro h
    obtain ⟨M,hM,hh⟩ := h.deficit
    refine ⟨?_,M/4,by positivity,Eventually.of_forall fun j => (hh j).trans_eq (by ring)⟩
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] using radial_of_aligned h
  rintro ⟨hl,D,_,hv⟩
  exact prepare hn hx hz hu hf hd h₀ hs ht hs' ht' hS hT hl hv


end Planar.OV
