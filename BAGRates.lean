import BAGGap
import BAPRead
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAG
open Dimension ND NP NJ OP OT OQ BL HG
variable {n : ℕ} {A B C K Y : Set (Space n)} {a r b c t l d : ℝ}
  {S H J U : ℕ → Set (Space n)} {δ : ℕ → ℝ} {F : Dir n → ℝ}
  {ω : Dir n} {p : Dual n}
open Ref JS LU
variable {s u v y : ℝ} {f g : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {o w z x : Space n} {D N : ℝ}
open YR
variable {G : Dir n → ℝ} {P Q : ℕ → Space n → ℝ} {E : ℕ → Space n ≃L[ℝ] Space n}
  {O W : ℕ → Space n}

theorem left [Nontrivial (Space n)] (hn : 1<n) (h : Aligned K S H J δ F) :
    ∃ D>0, ∀ᶠ j in atTop, HG.delta (J j) (S j) ≤ D*δ j := by
  have hn' : 0<n := by omega
  obtain ⟨D,hD,he⟩ := bounded hn' h.pos (h.pair.mono fun _ hj => ⟨hj.c,hj.c0⟩)
    (h.pair.mono fun _ hj => ⟨hj.a,hj.a0⟩) (YR.normalize hn' (BAP.midpoint hn h))
  refine ⟨D,hD,?_⟩
  filter_upwards [he] with j hj
  rwa [HG.delta_symm]

theorem ends [Nontrivial (Space n)] (hn : 1<n) (h : Aligned K S H J δ F) :
    ∃ D>0, ∀ᶠ j in atTop, HG.delta (J j) (S j)+HG.delta (J j) (H j) ≤ D*δ j := by
  obtain ⟨D,hD,hd⟩ := left hn h
  obtain ⟨L,hL,hl⟩ := left hn (OT.swap h)
  refine ⟨D+L,by positivity,?_⟩
  filter_upwards [hd,hl] with j ha hb
  rw [add_mul]
  exact add_le_add ha hb

theorem trial_volume (hn : 0<n) (h : Aligned K S H J δ F)
    (hu : Tendsto (fun j => (volume.real (U j)-volume.real (J j))/δ j) atTop (𝓝 b)) :
    Tendsto (fun j => (volume.real (U j)-1)/δ j) atTop (𝓝 b) := by
  obtain ⟨D,_,hd⟩ := h.deficit
  have hh : Tendsto (fun j => (volume.real (J j)-1)/δ j) atTop (𝓝 0) := by
    have ht := h.scale.const_mul D
    rw [mul_zero] at ht
    refine squeeze_zero (fun j => div_nonneg (sub_nonneg.mpr ?_) (h.pos j).le)
      (fun j => (div_le_iff₀ (h.pos j)).mpr ?_) ht
    · rw [h.midpoint]
      exact mid_vol hn (h.left j) (h.right j) (h.unitA j).ge (h.unitB j).ge
    · simpa only [sq,mul_assoc] using hd j
  have ht := hu.add hh
  rw [add_zero] at ht
  exact ht.congr' (Eventually.of_forall fun j => by rw [←add_div,sub_add_sub_cancel])

theorem uniform_ball (hk : PR.Solid K) (hz : 0∈interior K)
    (hu : Good U) (hn : Near K U) :
    ∃ r>0, ∀ᶠ j in atTop, closedBall 0 r ⊆ U j := by
  let V := fun j => if PR.Solid (U j) then U j else K
  have hv (j) : PR.Solid (V j) := by unfold V; split <;> assumption
  have he : ∀ᶠ j in atTop, V j=U j := hu.mono fun _ h => if_pos h.1
  have hV : Near K V := hn.congr' (he.mono fun j hj => by simp only [hj])
  obtain ⟨r,hr,hh⟩ := PC.inner hk hz hv hV
  exact ⟨r,hr,(hh.and he).mono fun j hj => hj.2 ▸ hj.1.2⟩

end Planar.BAG
