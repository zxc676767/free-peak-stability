import YRMoving
import YRExact

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YR
open Dimension NP NJ OP OQ BL
open ND Ref OR OX
variable {m : ℕ} {s y t : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {d l k : ℕ → ℝ} {E β : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ} {Z : ℕ → Space (m+2)} {x : Space (m+2)}
open HG
variable {a : ℕ → ℝ} {u d₀ : ℝ} {f : Space (m+2) → ℝ}


private theorem all_heights {P : ℕ → ℝ → Prop} {S : Set ℝ}
    (hS : S.Nonempty)
    (h : ∀ a : ℕ → ℝ, (∀ j, a j∈S) → ∀ᶠ j in atTop, P j (a j)) :
    ∀ᶠ j in atTop, ∀ y∈S, P j y := by
  have aux (j) : ∃ b∈S, P j b → ∀ y∈S, P j y := by
    by_cases hc : ∀ y∈S, P j y
    · exact ⟨hS.choose,hS.choose_spec,fun _ => hc⟩
    push_neg at hc
    obtain ⟨y,hy,hh⟩ := hc
    exact ⟨y,hy,fun hp => (hh hp).elim⟩
  choose a ha he using aux
  exact (h a ha).mono fun j hj => he j hj

/-- Both sides of the anchor are treated, including arbitrarily small
separations, heights unbounded above, and heights approaching zero. -/
theorem uniform (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (β : ℝ) (x : Space (m+2)) (ht : 0<t) :
    ∃ C>0, ∀ᶠ j in atTop, ∀ y>0, rate s (l j) (d j) (G j) β x y t ≤ C := by
  let C := |QC.cost Y F β x|+1
  have hc : 0<C := by unfold C; positivity
  have hu : QC.cost Y F β x<C := (le_abs_self _).trans_lt (lt_add_one _)
  let P := fun j y => rate s (l j) (d j) (G j) β x y t ≤ C
  have ha : ∀ᶠ j in atTop, ∀ y∈Ioo (0:ℝ) t, P j y := by
    apply all_heights (nonempty_Ioo.mpr ht)
    intro a h
    have hv := rate_left hk hz hf hr hd hd' hl hl' hG β x
      (a:=a) (fun j => (h j).1) (fun j => (h j).2)
    exact (hv.eventually_lt_const hu).mono fun j hj => hj.le
  have hb : ∀ᶠ j in atTop, ∀ y∈Ioi t, P j y := by
    apply all_heights nonempty_Ioi
    intro a h
    have hv := rate_right hk hz hf hr hd hd' hl hl' hG β x ht (a:=a) h
    exact (hv.eventually_lt_const hu).mono fun j hj => hj.le
  refine ⟨C,hc,?_⟩
  filter_upwards [ha,hb] with j hj hj' y hy
  rcases lt_trichotomy y t with hl₀|rfl|hr₀
  · exact hj y ⟨hy,hl₀⟩
  · simpa only [rate,ZU.step_same,abs_zero,div_zero] using hc.le
  exact hj' y hr₀

theorem envelope (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (β : ℝ) (x : Space (m+2)) (ht : 0<t) :
    ∃ C>0, ∀ᶠ j in atTop, ∀ y>0, delta (level (G j) y)
      (shell (trial s (l j) (d j) (G j) β x t) ((l j*d j) • x)
        (T s y+2*l j+l j*d j*β))/(l j*d j) ≤ C*(1+T s y^(m+2)) := by
  obtain ⟨L,hL,hb⟩ := uniform hk hz hf hr hd hd' hl hl' hG β x ht
  have hp := T_pos s ht
  refine ⟨3^(m+2)*(1+(T s t)⁻¹)*L,by positivity,?_⟩
  filter_upwards [hb,hl'.eventually_lt_const one_pos,
    (denom_limit s β t hl' hd').eventually_const_lt hp] with j hj hu hj'
  intro y hy
  have hh := ZU.rad_pos s (hl j) hy
  change HG.delta _ (BL.shell _ _ (denom s (l j) (d j) β y))/_ ≤ _
  rw [trial_exact _ _ (hl j) (hd j) hy ht hj',mul_right_comm _ L]
  exact (mul_le_mul_of_nonneg_left (hj y hy)
    (mul_nonneg (pow_nonneg hh.le _) (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (ZU.prefactor (by omega) s (hl j) hu.le hy ht) hL.le)

end Planar.YR
