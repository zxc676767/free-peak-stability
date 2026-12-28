import IKScale
import IKObstacle
import IGHRecovery
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IGH
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L E : ℝ}
  {F : Dir (m+2) → ℝ} {δ d l : ℕ → ℝ}
  {G : ℕ → Space (m+2) → ℝ} {R : ℕ → Trial m}


open JS OP LU OW
variable {r u v : ℝ} {Z : ℕ → Space (m+2)} {a : ℕ → ℝ} {p : Space (m+2)}

def Realized (s r : ℝ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ)
    (H : ℕ → Set (Space (m+2))) (δ : ℕ → ℝ) (Z : ℕ → Space (m+2)) (p : Space (m+2)) :=
  ∃ (b : ℝ) (x : Space (m+2)) (c : ℝ), c∈Ioo (-1:ℝ) 1 ∧
    let R := ICY.raw K F b x
    IGM.fit s K F (ICW.supportMask K p) b x = IGM.peak s K F p ∧
    Integrable (ICY.actual K p s c R) (IBF.weight K) ∧
    (∫ ω, ICY.actual K p s c R ω ∂IBF.weight K) = IGM.peak s K F p ∧
    ∀ y≥0, ∃ U : ℕ → Set (Space (m+2)),
      (∀ᶠ j in atTop, PR.Solid (U j) ∧ 0∈interior (U j) ∧ Z j∈U j) ∧
      OQ.Near K U ∧
      Tendsto (fun j => ∫ ω, IAC.price K (H j) (U j) (δ j)
        (fun ω => IK.offset r*F ω + y*ICY.trial K p s c R ω) ω ∂σ (m+2)) atTop (𝓝 0) ∧
      Tendsto (fun j => (volume.real (U j)-volume.real (H j))/δ j) atTop
        (𝓝 (-y*((m+2:ℕ):ℝ)*YH.q (m+2) s*b))

theorem nested (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hf : ICX.Factored K F) (hp : p∈K) (hZ : Tendsto Z atTop (𝓝 p))
    (ha : Tendsto a atTop (𝓝 r)) (hr : r∈Ioo (0:ℝ) 1)
    (hm : ∀ᶠ j in atTop, a j∈Ioo (0:ℝ) 1 ∧
      ∀ x∈T j, a j • x + (1-a j) • Z j ∈ S j) :
    Realized s r K F H δ Z p := by
  obtain ⟨_,_,_,hm'⟩ := motion h hs
  obtain ⟨b,x,hx⟩ := IGM.attained hm' (by omega) hs (ICW.mask_compact h.center h.body p).measurableSet
  obtain ⟨c,hc,hi,he,_,_,_,hv⟩ := ICY.volume_best (by omega) hs h hf hp b x
  refine ⟨b,x,c,hc,hx,hi,he.trans hx,fun y hy => ?_⟩
  obtain ⟨U,hu,hn,hl⟩ := (IK.scaled_trial (by omega) h hf hp hZ (IK.obstacle h ha hr hm)
    hs hc (ICY.raw_int (by omega) h.body h.center (h.square.integrable (by norm_num)) b x)
    (ICY.raw_factored hf b x) hy).diagonal
  exact ⟨U,hu,hn,hl,hv _ y U (hu.mono fun _ hu' => ⟨hu'.1,hu'.2.1⟩) hl⟩

def Centered (s r : ℝ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ)
    (S T H : ℕ → Set (Space (m+2))) (δ : ℕ → ℝ) :=
  ∃ (l : ℕ → ℕ) (a : ℕ → ℝ) (Z : ℕ → Space (m+2)) (p : Space (m+2)),
    StrictMono l ∧ p∈K ∧ Tendsto Z atTop (𝓝 p) ∧ Tendsto a atTop (𝓝 r) ∧
    (∀ᶠ j in atTop, a j∈Ioo (0:ℝ) 1 ∧ ∀ x∈T (l j), a j • x + (1-a j) • Z j ∈ S (l j)) ∧
    Realized s r K F (H ∘ l) (δ ∘ l) Z p

end Planar.IGH