import IGMMax
import IDEUniform
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IGM
open Dimension ND NP NJ OP OQ BL HG QC YH IDE
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {s b c : ℝ} {x : Space n} {C D : Set (Dir n)}
variable {p u v : Space n}
open ICW

theorem vanish_fit (h : Motion K S H d F) (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (P : ℕ → Space n) (B : ℕ → ℝ) (X : ℕ → Space n) :
    Tendsto (fun j => fit s K F (supportMask K (P j)) (B j) (X j)-YJ.fitScore s K F (B j) (X j))
      atTop (𝓝 0) ↔ Tendsto (fun j => contactMass (σ n) (supportMask K (P j))
        (YJ.residual K F (B j) (X j))) atTop (𝓝 0) := by
  let R := fun j => YJ.residual K F (B j) (X j)
  let T := fun j => supportMask K (P j)
  have hg := vanishing hn hs (fun j => YJ.plus_nn (σ n) (R j))
    (fun j => YJ.minus_nn ((σ n).restrict (T j)ᶜ) (R j))
    (fun j => YJ.minus_nn ((σ n).restrict (T j)) (R j))
  have he (j) := IDE.split (YJ.residual_int h (B j) (X j))
    (mask_compact h.interior h.body (P j)).measurableSet
  unfold T R at hg
  simp only [he] at hg
  exact hg

theorem vanish_peak [Nontrivial (Space n)] (h : Motion K S H d F) (hn : 1<n)
    (hs : 0<1+(n:ℝ)*s) (P : ℕ → Space n) :
    Tendsto (fun j => peak s K F (P j)) atTop (𝓝 (YJ.joint s K F)) ↔
    ∃ (B : ℕ → ℝ) (X : ℕ → Space n),
      Tendsto (fun j => YJ.fitScore s K F (B j) (X j)) atTop (𝓝 (YJ.joint s K F)) ∧
      Tendsto (fun j => contactMass (σ n) (supportMask K (P j))
        (YJ.residual K F (B j) (X j))) atTop (𝓝 0) := by
  have hm j := (mask_compact h.interior h.body (P j)).measurableSet
  constructor
  · intro hp
    choose B X he using fun j => attained h hn hs (hm j)
    have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun j => YJ.joint_le h hs (B j) (X j))
      (fun j => (free_le h hn hs (hm j) _ _).trans_eq (he j))
    refine ⟨B,X,ht,(vanish_fit h hn hs P B X).mp ?_⟩
    simp only [he]
    simpa only [sub_self] using hp.sub ht
  · rintro ⟨B,X,ht,hz⟩
    have ha := ((vanish_fit h hn hs P B X).mpr hz).add ht
    simp only [sub_add_cancel,zero_add] at ha
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
      (fun j => (premium h hn hs (P j)).1)
      (fun j => joint_le h hn hs (hm j) (B j) (X j))
end Planar.IGM