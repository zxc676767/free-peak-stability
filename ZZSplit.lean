import ZZFit
import ZZSelect

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZZ
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s u y z : ℝ} {Y : Set (Space (m+2))}
  {G g : ℕ → Space (m+2) → ℝ} {f q : Space (m+2) → ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

theorem subrecovery (hr : Recovery Y 0 2 F E d R) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    Recovery Y 0 2 F E (d ∘ p) (R ∘ p) where
  nearA := (show Tendsto _ _ _ from hr.nearA).comp hp
  nearB := (show Tendsto _ _ _ from hr.nearB).comp hp
  trace _ ht := PC.uniform_parameters (W:=fun j t =>
    error 2 (ON.segment (R j).A (R j).B t) (R j).A (R j).B 0 (d j) F) hr.trace hp ht
  ridge _ ht := PC.uniform_parameters (W:=fun j t => (R j).G.energy (d j) t) hr.ridge hp ht

/-- Almost-everywhere saturation supplies the two required heights on any
common subsequence for which the signed volume errors are negligible. -/
theorem fit_sub (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (h₀ : (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0)
    (hg : ∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s)
    {p : ℕ → ℕ} (hp : StrictMono p)
    (ha : ∀ᵐ y ∂volume, Tendsto (fun j =>
      XU.density (G (p j)) (g (p j)) (l (p j)*d (p j)) y) atTop
      (𝓝 (XT.profile (m+2) s (QC.best Y F) y)))
    (hv : ∀ t>0, Tendsto (fun j => (volume.real (level (G (p j)) t) -
      volume.real (HI.slice (g (p j)) (M (G (p j))) t))/(l (p j)*d (p j))) atTop (𝓝 0)) :
    ∃ x, QC.best Y F=QC.cost Y F 0 x := by
  obtain ⟨y,hy,hy'⟩ := side ha (XT.cut_spec hs).1
  obtain ⟨z,hz',hz''⟩ := side ha (lt_add_one (XT.cut (m+2) s))
  have ht := hp.tendsto_atTop
  exact fit (G:=G ∘ p) (g:=g ∘ p) (l:=l ∘ p) hk hz hf (subrecovery hr ht)
    (fun _ => hd _) (hd'.comp ht) (fun _ => hl _) (hl'.comp ht) hs
    (ht.eventually hG) h₀ (ht.eventually hg) hy.1 hy.2 hz'.1 hy' hz'' hv

end Planar.ZZ
