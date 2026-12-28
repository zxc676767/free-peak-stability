import QCDistance
import QAResult
import QBMove
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QC
open Dimension ND NP NJ OP OQ BL HG
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ}

variable [Nontrivial (Space n)] {p : ℕ → ℕ} {B₀ : ℝ}

structure Motion (K : Set (Space n)) (S H : ℕ → Set (Space n)) (d : ℕ → ℝ) (F : Dir n → ℝ) : Prop where
  pos : 0<n
  body : PR.Solid K
  interior : 0∈_root_.interior K
  left : ∀ j, PR.Solid (S j)
  right : ∀ j, PR.Solid (H j)
  first : Near K S
  last : Near K H
  scale : ∀ j, 0<d j
  small : Tendsto d atTop (𝓝 0)
  square : MemLp F 2 (σ n)
  trace₁ : Tendsto (fun j => error 2 (S j) (H j) (S j) 0 (d j) F) atTop (𝓝 0)
  trace₂ : Tendsto (fun j => error 2 (H j) (H j) (S j) 0 (d j) F) atTop (𝓝 0)

omit [Nontrivial (Space n)] in
theorem Motion.restrict (h : Motion K S H d F) (hp : StrictMono p) :
    Motion K (S ∘ p) (H ∘ p) (d ∘ p) F :=
  ⟨h.pos,h.body,h.interior,fun _ => h.left _,fun _ => h.right _,
    (show Tendsto _ _ _ from h.first).comp hp.tendsto_atTop,
    (show Tendsto _ _ _ from h.last).comp hp.tendsto_atTop,fun _ => h.scale _,
    h.small.comp hp.tendsto_atTop,h.square,h.trace₁.comp hp.tendsto_atTop,h.trace₂.comp hp.tendsto_atTop⟩

theorem Motion.limit (h : Motion K S H d F) (hκ : ∀ j, 0<k j)
    (ha : Tendsto (fun j => (k j-1)/d j) atTop (𝓝 β))
    (hb : Tendsto (fun j => (d j)⁻¹ • Z j) atTop (𝓝 x)) :
    Tendsto (fun j => delta (S j) (shell (H j) (Z j) (k j))/d j)
      atTop (𝓝 (cost K F β x)) := by
  obtain ⟨_,_,hi⟩ := PC.inner h.body h.interior h.left h.first
  obtain ⟨_,hj,h₀⟩ := QB.shell_geometry h.body h.interior h.last h.right h.scale h.small hκ ha hb
  exact distance_limit (J:=fun j => shell (H j) (Z j) (k j)) h.pos h.body h.interior
    (hi.mono fun j h' => ⟨h.left j,h'.1⟩) (h₀.mono fun j h' => ⟨h.right j,h'.1⟩)
    (h₀.mono fun j h' => ⟨hj j,h'.2⟩) h.scale h.square
    (QA.radial_limit h.pos h.body h.interior h.left h.right h.first h.last h.scale
      (good_two h.square) h.trace₁ h.trace₂)
    (QB.power_limit h.pos h.body h.interior h.last h.right h.scale h.small hκ ha hb)

theorem Motion.base (h : Motion K S H d F) :
    Tendsto (fun j => delta (S j) (H j)/d j) atTop (𝓝 (cost K F 0 0)) := by
  simpa [BL.shell] using h.limit (k:=fun _ => 1) (Z:=fun _ => 0) (β:=0) (x:=0)
    (fun _ => zero_lt_one) (by simp) (by simp)
end Planar.QC
