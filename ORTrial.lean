import ORUniform
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

structure Trial (m : ℕ) where
  A : Set (Space (m+2))
  B : Set (Space (m+2))
  G : Data A B

def fits (X : Set (Space (m+2))) (ξ : Space (m+2)) (k : ℕ)
    (f : Dir (m+2) → ℝ) (E ε d : ℝ) (R : Trial m) :=
  hausdorffDist X R.A<ε ∧ hausdorffDist X R.B<ε ∧
  ∀ t∈Ioo (0:ℝ) 1, ξ∈interior (ON.segment R.A R.B t) ∧
    error k (ON.segment R.A R.B t) R.A R.B ξ d f<ε ∧
    |energy R.A R.B d t-E|<ε

theorem recovery_stage (hx : PR.Solid X) (hf : Good k f) (hE : Exact X ξ k f E)
    (hd : ∀ j, δ j∈Ioo (0:ℝ) 1) (h₀ : Tendsto δ atTop (𝓝 0)) (he : 0<ε) :
    ∀ᶠ j in atTop, ∃ R, fits X ξ k f E ε (δ j) R := by
  obtain ⟨r,hr,hb⟩ := hE.1 (E-ε/2) (sub_lt_self _ (half_pos he))
  obtain ⟨Y,Z,W,hy,hz,hw,py,pz,pw,hξ,hx',hl,hq⟩ :=
    poly_triple hx hf (lt_min he hr) (hE.2 (E+ε) (lt_add_of_pos_right _ he))
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hx'
  obtain ⟨hl₁,hl₂⟩ := lt_min_iff.mp hl
  have hs := hb Y Z W hy hz hw hξ hd₂ hl₂
  have hh : |Q Y Z W-E|<ε := abs_lt.mpr ⟨by linarith only [hs,he],by linarith only [hq]⟩
  let A := fun j => ON.segment Y Z (δ j)
  let B := fun j => ON.segment Y W (δ j)
  have hi := fun j => Ioo_subset_Icc_self (hd j)
  have ha (j) : PR.Solid (A j) := stable hy hz (hi j)
  have hb' (j) : PR.Solid (B j) := stable hy hw (hi j)
  have hA : Near Y A := collapse hy hz hi h₀
  have hB : Near Y B := collapse hy hw hi h₀
  have hdiff (j) : Diff (A j) (B j) Z W (δ j) := by
    intro p
    unfold A B
    rw [support hy hw (hi j),support hy hz (hi j)]
    ring
  have hv := uniform_energy hy ha hb' hA hB hz hw (fun j => (hd j).1) hdiff hh hξ hf hl₁
  filter_upwards [hA.move hy hx hd₁,hB.move hy hx hd₁,hv] with j hj hj' hj''
  obtain ⟨G⟩ := data_exists (ha j) (hb' j) (poly_segment py pz (hd j)) (poly_segment py pw (hd j))
  exact ⟨⟨A j,B j,G⟩,hj,hj',hj''⟩

end Planar.OR
