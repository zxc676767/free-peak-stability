import YKRead
import YKShift
import YKMass
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YK
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β k₀ δ ε M : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F G : Dir n → ℝ} {ω : Dir n} {p : Dual n}

theorem maximize (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hh : ∀ j, PR.Solid (H j)) (hj : ∀ j, PR.Solid (J j))
    (hS : Near K S) (hH : Near K H) (hJ : Near K J) (hd : ∀ j, 0<d j)
    (hf : MemLp F 2 (σ n)) (hg : MemLp G 2 (σ n))
    (h₁ : Reads K S H d F) (h₂ : Reads K J H d G)
    (h₃ : Tendsto (fun j => ∫ ω, excess (S j) (J j) (d j) ω ∂σ n) atTop (𝓝 0)) :
    Reads K (fun j => upper (S j) (J j)) H d (F⊔G) := by
  obtain ⟨_,_,hs'⟩ := PC.inner hk hi hs hS
  obtain ⟨_,_,hh'⟩ := PC.inner hk hi hh hH
  obtain ⟨_,_,hj'⟩ := PC.inner hk hi hj hJ
  unfold Reads at *
  have ht := (h₁.add h₂).add h₃
  rw [zero_add,zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hs',hh',hj'] with j ha hb hc
  have hv := read_int hn hk hi (hs j) ha.1 (hh j) hb.1 (d j) hf
  have hw := read_int hn hk hi (hj j) hc.1 (hh j) hb.1 (d j) hg
  have hm := (excess_mass hn (hs j) ha.1 (hj j) hc.1 (d j)).1
  have hl : Integrable (fun ω => errorAt (S j) (H j) K (d j) F ω+
      errorAt (J j) (H j) K (d j) G ω) (σ n) := hv.add hw
  rw [←integral_add hv hw,←integral_add hl hm]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hl.add hm) ?_
  exact Eventually.of_forall fun ω =>
    (three (hs j) ha.1 (hj j) hc.1 hk hi (hd j) (H j) F G ω).2.2

/-- Two radial expansions in a common chart, together with just one
endpoint support expansion, suffice for both lattice operations. -/
theorem pair [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hh : ∀ j, PR.Solid (H j)) (hj : ∀ j, PR.Solid (J j))
    (hS : Near K S) (hH : Near K H) (hJ : Near K J) (hd : ∀ j, 0<d j)
    (hf : MemLp F 2 (σ n)) (hg : MemLp G 2 (σ n))
    (h₁ : Reads K S H d F) (h₂ : Reads K J H d G)
    (ht : Tendsto (fun j => error 2 (S j) (J j) (S j) 0 (d j) (F-G)) atTop (𝓝 0)) :
    Reads K (fun j => upper (S j) (J j)) H d (F⊔G) ∧
    Reads K (fun j => S j ∩ J j) H d (F⊓G) ∧
    Tendsto (fun j => volume.real (upper (S j) (J j) \ (S j∪J j))/d j) atTop (𝓝 0) := by
  obtain ⟨ha,hb⟩ := reduce hn hk hi hs hh hj hS hH hJ hd hf hg h₁ h₂
  have he := excess_limit hn hk hi hs hj hS hJ hd (hf.sub hg) ht ha.limit
  refine ⟨maximize hn hk hi hs hh hj hS hH hJ hd hf hg h₁ h₂ he,hb,?_⟩
  obtain ⟨_,_,hs'⟩ := PC.inner hk hi hs hS
  obtain ⟨_,_,hj'⟩ := PC.inner hk hi hj hJ
  have hl := he.div_const (n:ℝ)
  rw [zero_div] at hl
  refine hl.congr' ?_
  filter_upwards [hs',hj'] with j h₃ h₄
  rw [(excess_mass hn (hs j) h₃.1 (hj j) h₄.1 (d j)).2,
    mul_div_cancel_left₀ _ (by positivity : (n:ℝ)≠0)]

/-- Radial perturbations of a moving endpoint under translations and
positive dilations have convex representatives for both maximum and
minimum. The entire excess outside the union is negligible. -/
theorem envelope [Nontrivial (Space n)] (h : QC.Motion K S H d F)
    (hκ : ∀ j, 0<k j) (ha : Tendsto (fun j => (k j-1)/d j) atTop (𝓝 β))
    (hb : Tendsto (fun j => (d j)⁻¹ • Z j) atTop (𝓝 x)) :
    let J := fun j => shell (H j) (Z j) (k j)
    Reads K (fun j => upper (S j) (J j)) H d (F⊔move K β x) ∧
    Reads K (fun j => S j ∩ J j) H d (F⊓move K β x) ∧
    Tendsto (fun j => volume.real (upper (S j) (J j) \ (S j∪J j))/d j) atTop (𝓝 0) := by
  intro J
  obtain ⟨hJ,hj,_⟩ := QB.shell_geometry h.body h.interior h.last h.right h.scale h.small hκ ha hb
  refine pair h.pos h.body h.interior h.left h.right hj h.first h.last hJ h.scale h.square
    (move_mem h.body h.interior β x) ?_ ?_ (shift h hκ ha hb)
  · exact QA.radial_limit h.pos h.body h.interior h.left h.right h.first h.last h.scale
      (good_two h.square) h.trace₁ h.trace₂
  exact QB.power_limit h.pos h.body h.interior h.last h.right h.scale h.small hκ ha hb

end Planar.YK
