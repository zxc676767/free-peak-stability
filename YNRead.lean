import YNIntegral
import YDPoint
import YDResult
import YMFull
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YN
open Ref YR
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {W : ℕ → Set (Space (m+2))} {β y t s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


open OP
variable {U : Dir (m+2) → ℝ} {g : ℕ → Space (m+2) → ℝ}
  {b : ℕ → ℝ} {X : ℕ → Space (m+2)} {c v u : ℝ}

theorem read (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hg : ∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s)
    (hb : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (ht : 0<t)
    (ht' : (T s t)⁻¹=YH.q (m+2) s)
    (hw : ∀ᶠ j in atTop, PR.Solid (W j) ∧ 0∈interior (W j) ∧
      delta (W j) (trial s (l j) (d j) (G j) (b j) (X j) t)/(l j*d j) ≤ C ∧
      ∀ y>0, HI.slice (g j) (M (G j)) y =
        shell (W j) ((l j*d j) • X j) (T s y+2*l j+l j*d j*b j)) :
    let A := fun z j => trial s (l j) (d j) (G j) (b j) (X j) z
    let D := fun j => l j*d j
    let U := YJ.residual Y F β x
    let V := fun j => YP.radial (A t j) (W j) (D j)
    (∀ᶠ j in atTop, Integrable (V j) (σ (m+2))) ∧
    Tendsto (fun j => (∫ y in Ioi 0, XU.density (G j) (g j) (D j) y) -
      (∫ y in Ioi 0, proxy (m+2) s U (V j) y)) atTop (𝓝 0) ∧
    Tendsto (fun j => (∫ y in Ioi 0, ZZ.signedLoss (G j) (g j) (D j) y) -
      (∫ y in Ioi 0, drift (m+2) s U (V j) y)) atTop (𝓝 0) := by
  intro A D U V
  have hn : 0<m+2 := by omega
  have hp (j) : 0<D j := mul_pos (hl j) (hd j)
  have hi := YJ.residual_int (ZT.recovery_motion hk hz hf hr hd hd') β x
  have hA (y) (hy : 0<y) : ∀ᶠ j in atTop, PR.Solid (A y j) ∧ 0∈interior (A y j) :=
    (variable_geometry hk hz hr hl hl' hd' hG hb hx hy).2.2
  have hW := hw.mono fun _ hj => And.intro hj.1 hj.2.1
  have hB := hw.mono fun _ hj => hj.2.2.1
  have hj : ∀ᶠ j in atTop, Integrable (V j) (σ (m+2)) ∧ (∫ ω, |V j ω| ∂σ (m+2))≤C := by
    filter_upwards [hA t ht,hw] with j ha hw'
    have hl₁ := YD.l1 hn (hp j) ha.1 ha.2 hw'.1 hw'.2.1
    exact ⟨hl₁.1,hl₁.2.trans_le hw'.2.2.1⟩
  obtain ⟨K,_,hK⟩ := YD.envelope_of_delta hk hz hf hr hd hd' hl hl' hG hb hx ht
    (hw.mono fun _ h => h.1) hB
  have hex : ∀ᶠ j in atTop, ∀ y>0, XU.density (G j) (g j) (D j) y =
      Real.exp (-y)*(delta (level (G j) y) (HI.slice (g j) (M (G j)) y)/D j) := by
    filter_upwards [hG,hg] with j hj' hg' y _
    have hm := hj'.1.M_eq.1
    rw [XU.density,HI.gap_slice hm hj'.1 hg'.1,
      show HI.slice (G j) (M (G j)) y=level (G j) y from rfl,
      mul_left_comm _ (M (G j)),mul_div_mul_left _ _ hm.ne']
    ring
  refine ⟨hj.mono fun _ h => h.1,compare (C:=K) hn hs hi hj ?_ ?_ ?_⟩
  · filter_upwards [hG,hg] with j hg₁ hg₂
    exact ⟨(XU.density_int hg₁.1 hg₂.1 _).integrableOn,
      (ZZ.signed_int hg₁.1 hg₂.1 (hp j)).1.integrableOn⟩
  · filter_upwards [hG,hg,hw,hex,hK] with j hg₁ hg₂ hw' he hk' y hy
    rw [abs_of_nonneg (XU.density_nonneg hg₁.1 (hp j) (g j) y)]
    refine ⟨(ZZ.signed_int hg₁.1 hg₂.1 (hp j)).2.2 y,?_⟩
    rw [he y hy,hw'.2.2.2 y hy]
    exact mul_le_mul_of_nonneg_left (hk' y hy) (Real.exp_pos _).le
  intro y hy
  have hd₁ := variable_denom s y hb hl' hd'
  have h₁ : Strong (fun j ω => (power (A y j) ω-power (A t j) ω)/(((m+2:ℕ):ℝ)*D j))
      (fun ω => ((T s y)⁻¹-YH.q (m+2) s)*U ω) := by
    refine (variable_diff hk hz hf hr hd hd' hl hl' hG hb hx hy ht).congr
      (Eventually.of_forall fun _ _ => rfl) (fun ω => ?_)
    rw [←ht',mul_assoc]
    rfl
  obtain ⟨ha,hb'⟩ := YD.compare hn hp (hA t ht) (hA y hy) hW (hd₁.pow (m+2)) hB h₁
  have h₂ := ha.const_mul (Real.exp (-y))
  have h₃ := hb'.const_mul (Real.exp (-y))
  rw [mul_zero] at h₂ h₃
  constructor
  · refine h₂.congr' ?_
    filter_upwards [hw,hex,hd₁.eventually_const_lt (T_pos s hy)] with j hw' he hp'
    change 0<T s y+2*l j+l j*d j*b j at hp'
    rw [he y hy,hw'.2.2.2 y hy,←shell_trial (G j) (X j) (β:=b j) (u:=l j) (d₀:=d j)
      (y:=y) (s:=s) hp',delta_shell _ _ _ hp',mul_div_assoc,mul_sub]
    rfl
  refine h₃.congr' ?_
  filter_upwards [hw,hd₁.eventually_const_lt (T_pos s hy)] with j hw' hp'
  change 0<T s y+2*l j+l j*d j*b j at hp'
  rw [ZZ.signedLoss,hw'.2.2.2 y hy,←shell_trial (G j) (X j) (β:=b j) (u:=l j) (d₀:=d j)
    (y:=y) (s:=s) hp',shell_vol _ _ hp'.le,shell_vol _ _ hp'.le,←mul_sub,
    mul_div_assoc,mul_div_assoc,mul_sub]
  rfl
end Planar.YN
