import ZUBase

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZU
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s u d₀ y z : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {f : Space (m+2) → ℝ}
  {d l a b : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

def slice (P : Trial m) (s u y : ℝ) := ON.segment P.A P.B (PC.phase s u y)

/-- Both test heights may move with the index. Even when they coalesce,
their exact separation is the correct scale for the support trace. -/
theorem moving (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (ha : ∀ j, 0<a j) (hb : ∀ j, a j<b j) :
    QC.Motion Y (fun j => slice (R j) s (l j) (a j)) (fun j => slice (R j) s (l j) (b j))
      (fun j => step s (l j) (d j) (a j) (b j)) F := by
  have hb' (j) := (ha j).trans (hb j)
  let D := fun j => step s (l j) (d j) (a j) (b j)
  have hp (j) : 0<D j := step_pos s (hl j) (hd j) (ha j) (hb j)
  have ht : Tendsto D atTop (𝓝 0) :=
    squeeze_zero (fun j => (hp j).le)
      (fun j => step_bound s (hl j) (hd j) (ha j) (hb' j)) hd'
  let C := fun (t : ℕ → ℝ) j => slice (R j) s (l j) (t j)
  have hc (t : ℕ → ℝ) (ht : ∀ j, 0<t j) : (∀ j, PR.Solid (C t j)) ∧ Near Y (C t) ∧
      Tendsto (fun j => error 2 (C t j) (C b j) (C a j) 0 (D j) F) atTop (𝓝 0) := by
    let v := fun j => PC.phase s (l j) (t j)
    have hv (j) : v j∈Ioo (0:ℝ) 1 := PC.phase_in s (hl j) (ht j)
    have hv' (j) := Ioo_subset_Icc_self (hv j)
    have hU (j) := (R j).G.H.left
    have hH (j) := (R j).G.H.right
    refine ⟨fun j => OQ.stable (hU j) (hH j) (hv' j),
      hr.nearA.interval hr.nearB hk hU hH hv',?_⟩
    have hm := OX.readout hr (hG.mono fun j hj => ⟨hl j,hj.2⟩) a b v ha hb hv
    refine hm.congr' ?_
    filter_upwards [hG] with j hj
    rw [PC.sections (R j) (hl j) hj.2 (ha j),PC.sections (R j) (hl j) hj.2 (hb' j),
      ←step_eq s (d j) (hl j) (ha j) (hb' j)]
    rfl
  obtain ⟨h₁,h₂,h₃⟩ := hc a ha
  obtain ⟨h₄,h₅,h₆⟩ := hc b hb'
  exact ⟨by omega,hk,hz,h₁,h₄,h₂,h₅,hp,ht,hf,h₃,h₆⟩

end Planar.ZU
