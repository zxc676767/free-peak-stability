import ZUResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZZ
open Ref PC
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


/-- One common scalar coefficient controls the volume expansion at
every fixed positive height. It is the normalized median section volume. -/
theorem read_vol (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (h₀ : (∫ ω, OP.power Y ω * F ω ∂σ (m+2))=0) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 (volume.real Y)) ∧ ∀ y>0,
      Tendsto (fun j => (volume.real (level (G j) y)-c j*(T s y+2*l j)^(m+2))/
        (l j*d j)) atTop (𝓝 0) := by
  let t := XT.cut (m+2) s
  have ht : 0<t := (XT.cut_spec hs).1
  let A := fun j => ON.segment (R j).A (R j).B (phase s (l j) t)
  have hu (j) := (R j).G.H.left
  have hv (j) := (R j).G.H.right
  have hi (j) := Ioo_subset_Icc_self (phase_in s (hl j) ht)
  have ha : ∀ j, PR.Solid (A j) := fun j => OQ.stable (hu j) (hv j) (hi j)
  have he : Near Y A := hr.nearA.interval hr.nearB hk hu hv hi
  let c := fun j => volume.real (OX.sectionAt s (l j) t (G j))
  refine ⟨c,(he.mass hk ha).congr' ?_,?_⟩
  · filter_upwards [hG] with j hj
    unfold c
    rw [PC.sections (R j) (hl j) hj.2 ht]
  intro y hy
  refine (ZU.volume_limit hk hz hf hr hd hd' hl hl' hs hG 0 hy h₀).congr' ?_
  filter_upwards with j
  have hpos : 0<T s y+2*l j := ZU.rad_pos s (hl j) hy
  rw [ZU.model,BL.shell_vol _ _ hpos.le,mul_comm ((T s y+2*l j)^(m+2))]

end Planar.ZZ
