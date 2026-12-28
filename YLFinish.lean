import YLInside
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YL
open Dimension ND NP NJ OQ OR HG BL Ref OX
variable {m : ℕ} {s y t C : ℝ} {Y : Set (Space (m+2))}
  {G g : ℕ → Space (m+2) → ℝ} {d l : ℕ → ℝ} {E : ℝ}
  {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}

variable {f q : Space (m+2) → ℝ} {W : Set (Space (m+2))} {x : Space (m+2)}
  {u a δ β : ℝ}

theorem trial_price (hf : Law s f) (hq : Law s q) (hu : 0<u) (hδ : 0<δ) (ht : 0<t)
    (ha : 0≤2*u+u*δ*β)
    (hs : HI.slice q (M f) t = shell W ((u*δ) • x) (T s t+2*u+u*δ*β)) :
    delta W (YR.trial s u δ f β x t)/(u*δ) ≤ XU.density f q (u*δ) t/XT.w (m+2) s t := by
  have hd := mul_pos hu hδ
  have ht' := T_pos s ht
  have he : T s t≤T s t+2*u+u*δ*β := by linarith only [ha]
  have hp := ht'.trans_le he
  rw [XT.w,XU.density_ratio hf hq hd ht,hs,←YR.shell_trial f x hp,
    delta_shell _ _ _ hp,delta_symm W,div_le_div_iff₀ hd (mul_pos hd (pow_pos ht' _))]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht'.le he (m+2))
    (mul_nonneg (delta_nn (YR.trial s u δ f β x t) W) hd.le)]

theorem finish {W : ℕ → Set (Space (m+2))} {b : ℕ → ℝ} {X : ℕ → Space (m+2)}
    (hk : PR.Solid Y) (hz : 0∈interior Y) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hg : ∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s)
    (ht : 0<t) (hc : ∀ j, XU.density (G j) (g j) (l j*d j) t ≤ C)
    (hb : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x))
    (hw : ∀ᶠ j in atTop, Shape s (G j) (g j) (W j) ((l j*d j) • X j)
      (2*l j+l j*d j*b j)) :
    ∀ᶠ j in atTop, PR.Solid (W j) ∧ 0∈interior (W j) ∧
      delta (W j) (YR.trial s (l j) (d j) (G j) (b j) (X j) t)/(l j*d j) ≤ C/XT.w (m+2) s t ∧
      ∀ y>0, HI.slice (g j) (M (G j)) y = shell (W j) ((l j*d j) • X j)
        (T s y+2*l j+l j*d j*b j) := by
  let U := fun j => YR.trial s (l j) (d j) (G j) (b j) (X j) t
  have hp : ∀ᶠ j in atTop, 0≤2*l j+l j*d j*b j := by
    have ha := (hd'.mul hb).const_add 2
    rw [zero_mul,add_zero] at ha
    filter_upwards [ha.eventually_const_lt (by norm_num : (0:ℝ)<2)] with j hj
    linarith only [mul_pos (hl j) hj]
  have he : ∀ᶠ j in atTop, ∀ y>0, HI.slice (g j) (M (G j)) y = shell (W j) ((l j*d j) • X j)
        (T s y+2*l j+l j*d j*b j) := by
    filter_upwards [hw,hp] with j hj hj'
    intro y hy
    rw [add_assoc]
    exact hj.slices _ (add_pos_of_pos_of_nonneg (T_pos s hy) hj')
  let B := C/XT.w (m+2) s t
  have hprice : ∀ᶠ j in atTop, delta (W j) (U j)/(l j*d j) ≤ B := by
    filter_upwards [hG,hg,hp,he] with j hj hq ha ha'
    exact (trial_price hj.1 hq.1 (hl j) (hd j) ht ha (ha' t ht)).trans
      (div_le_div_of_nonneg_right (hc j) (XT.w_pos _ _ ht).le)
  have hu : Tendsto (fun j => B*(l j*d j)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using (hl'.mul hd').const_mul B
  have hd₀ : Tendsto (fun j => delta (W j) (U j)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => delta_nn _ _)
      (hprice.mono fun j hj => (div_le_iff₀ (mul_pos (hl j) (hd j))).mp hj) hu
  obtain ⟨hn,_,hi⟩ := YR.variable_geometry hk hz hr hl hl' hd' hG hb hx ht
  have hz' := inside hk hz hn (hi.mono fun _ hj => hj.1) (hw.mono fun _ hj => hj.body) hd₀
  filter_upwards [hw,hz',hprice,he] with j hj h₁ h₂ h₃
  exact ⟨hj.body,h₁,h₂,h₃⟩

end Planar.YL
