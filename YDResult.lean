import YDMoving

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YD
open Dimension NP NJ OP OQ BL
open ND Ref OR OX
variable {m : ℕ} {s y t : ℝ} {Y : Set (Space (m+2))}
  {G : ℕ → Space (m+2) → ℝ} {d l k : ℕ → ℝ} {E β : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ} {Z : ℕ → Space (m+2)} {x : Space (m+2)}
open HG
variable {a : ℕ → ℝ} {u d₀ : ℝ} {f : Space (m+2) → ℝ}
open YR (rate jump ratio denom trial trial_exact variable_geometry variable_denom)
variable {b : ℕ → ℝ} {X : ℕ → Space (m+2)}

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
    (hb : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (ht : 0<t) :
    ∃ C>0, ∀ᶠ j in atTop, ∀ y>0, rate s (l j) (d j) (G j) (b j) (X j) y t ≤ C := by
  let C := |QC.cost Y F β x|+1
  have hc : 0<C := by unfold C; positivity
  have hu : QC.cost Y F β x<C := (le_abs_self _).trans_lt (lt_add_one _)
  let P := fun j y => rate s (l j) (d j) (G j) (b j) (X j) y t ≤ C
  have ha : ∀ᶠ j in atTop, ∀ y∈Ioo (0:ℝ) t, P j y := by
    apply all_heights (nonempty_Ioo.mpr ht)
    intro a h
    have hv := rate_left hk hz hf hr hd hd' hl hl' hG hb hx
      (a:=a) (fun j => (h j).1) (fun j => (h j).2)
    exact (hv.eventually_lt_const hu).mono fun j hj => hj.le
  have hb : ∀ᶠ j in atTop, ∀ y∈Ioi t, P j y := by
    apply all_heights nonempty_Ioi
    intro a h
    have hv := rate_right hk hz hf hr hd hd' hl hl' hG hb hx ht (a:=a) h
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
    (hb : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (ht : 0<t) :
    ∃ C>0, ∀ᶠ j in atTop, ∀ y>0, delta (level (G j) y)
      (shell (trial s (l j) (d j) (G j) (b j) (X j) t) ((l j*d j) • X j)
        (T s y+2*l j+l j*d j*b j))/(l j*d j) ≤ C*(1+T s y^(m+2)) := by
  obtain ⟨L,hL,hbnd⟩ := uniform hk hz hf hr hd hd' hl hl' hG hb hx ht
  have hp := T_pos s ht
  refine ⟨3^(m+2)*(1+(T s t)⁻¹)*L,by positivity,?_⟩
  filter_upwards [hbnd,hl'.eventually_lt_const one_pos,
    (variable_denom s t hb hl' hd').eventually_const_lt hp] with j hj hu hj'
  intro y hy
  have hh := ZU.rad_pos s (hl j) hy
  change HG.delta _ (BL.shell _ _ (denom s (l j) (d j) (b j) y))/_ ≤ _
  rw [trial_exact _ _ (hl j) (hd j) hy ht hj',mul_right_comm _ L]
  exact (mul_le_mul_of_nonneg_left (hj y hy)
    (mul_nonneg (pow_nonneg hh.le _) (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (ZU.prefactor (by omega) s (hl j) hu.le hy ht) hL.le)


theorem offset_pos (hb : Tendsto b atTop (𝓝 β)) (hl : ∀ j, 0<l j)
    (hl' : Tendsto l atTop (𝓝 0)) (hd' : Tendsto d atTop (𝓝 0)) :
    ∀ᶠ j in atTop, 0<2*l j+l j*d j*b j ∧ 2*l j+l j*d j*b j ≤ 4*l j ∧ 2*l j+l j*d j*b j ≤ 1 := by
  have h₁ : Tendsto (fun j => 2+d j*b j) atTop (𝓝 2) := by
    simpa only [zero_mul,add_zero] using (hd'.mul hb).const_add 2
  filter_upwards [h₁.eventually_const_lt (by norm_num : (0:ℝ)<2),
    h₁.eventually_lt_const (by norm_num : (2:ℝ)<4),
    hl'.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with j hp hu hj
  rw [show 2*l j+l j*d j*b j=(2+d j*b j)*l j by ring]
  have he := mul_le_mul_of_nonneg_right hu.le (hl j).le
  exact ⟨mul_pos hp (hl j),he,he.trans (by linarith only [hj])⟩

private theorem scale_power {a b : ℝ} (n : ℕ) (ha : 0<a) (hb : 0<b) (hb' : b≤1) :
    (a+b)^n ≤ 2^n*(1+a^n) := by
  have hh : a+b ≤ 2*max 1 a := by
    linarith only [hb',le_max_left (1:ℝ) a,le_max_right (1:ℝ) a]
  have hd : (max 1 a)^n ≤ 1+a^n := by
    rcases le_total a 1 with h|h
    · rw [max_eq_left h,one_pow]
      exact le_add_of_nonneg_right (pow_nonneg ha.le _)
    rw [max_eq_right h]
    exact le_add_of_nonneg_left zero_le_one
  refine (pow_le_pow_left₀ (add_pos ha hb).le hh n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

/-- A perturbation of the trial body of order at most the recovery
scale in symmetric difference preserves the common majorant. -/
theorem envelope_of_delta (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hb : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (ht : 0<t)
    {W : ℕ → Set (Space (m+2))} {B : ℝ}
    (hW : ∀ᶠ j in atTop, PR.Solid (W j))
    (hB : ∀ᶠ j in atTop, delta (W j) (trial s (l j) (d j) (G j) (b j) (X j) t)/(l j*d j) ≤ B) :
    ∃ C>0, ∀ᶠ j in atTop, ∀ y>0, delta (level (G j) y)
      (shell (W j) ((l j*d j) • X j) (T s y+2*l j+l j*d j*b j))/(l j*d j) ≤
        C*(1+T s y^(m+2)) := by
  obtain ⟨C,hC,hbnd⟩ := envelope hk hz hf hr hd hd' hl hl' hG hb hx ht
  refine ⟨C+2^(m+2)*|B|,by positivity,?_⟩
  filter_upwards [hbnd,hG,hW,hB,offset_pos hb hl hl' hd',
    (variable_geometry hk hz hr hl hl' hd' hG hb hx ht).2.2] with j hj hg hw ht' hu hk' y hy
  let A := trial s (l j) (d j) (G j) (b j) (X j) t
  let z := (l j*d j) • X j
  let r := T s y+2*l j+l j*d j*b j
  have hp := T_pos s hy
  have hr' : 0<r := by rw [show r = T s y+(2*l j+l j*d j*b j) by unfold r;ring];exact add_pos hp hu.1
  have hpow : r^(m+2) ≤ 2^(m+2)*(1+T s y^(m+2)) := by
    unfold r
    rw [add_assoc]
    exact scale_power _ hp hu.1 hu.2.2
  have hh := delta_triangle (hg.1.level_compact y)
    (BL.shell_compact hk'.1 z r) (BL.shell_compact hw z r)
  refine (div_le_div_of_nonneg_right hh (mul_pos (hl j) (hd j)).le).trans ?_
  rw [add_div,add_mul C,delta_shell _ _ _ hr',mul_div_assoc,delta_symm A,
    mul_right_comm (2^_) (|B|)]
  exact add_le_add (hj y hy) (mul_le_mul hpow (ht'.trans (le_abs_self _))
    (div_nonneg (delta_nn _ _) (mul_pos (hl j) (hd j)).le) (by positivity))

end Planar.YD
