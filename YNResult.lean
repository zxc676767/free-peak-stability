import YNRead
import YNTransfer
import YMResult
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

theorem equality (hk : PR.Solid Y) (hz : 0∈interior Y)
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
        shell (W j) ((l j*d j) • X j) (T s y+2*l j+l j*d j*b j))
    (hE : 0<E) (he : Tendsto (fun j => Planar.V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E))
    (hc : c ∈ Ioo (-1:ℝ) 1)
    (hbal : YJ.Balance (m+2) s c (YJ.posMass Y F β x) (YJ.negMass Y F β x)) :
    let A := fun z j => trial s (l j) (d j) (G j) (b j) (X j) z
    let D := fun j => l j*d j
    let U := YJ.residual Y F β x
    let V := fun j => YP.radial (A t j) (W j) (D j)
    Tendsto (fun j => BL.tv (G j) (g j)/D j) atTop (𝓝 (YJ.joint s Y F/(2*volume.real Y))) ↔
      YJ.fitScore s Y F β x = YJ.joint s Y F ∧
      Tendsto (fun j => ∫ ω, |V j ω - YJ.profile (m+2) s c (U ω)| ∂σ (m+2)) atTop (𝓝 0) := by
  intro A D U V
  have hn : 0<m+2 := by omega
  have hp (j) : 0<D j := mul_pos (hl j) (hd j)
  have hm := ZT.recovery_motion hk hz hf hr hd hd'
  have hi : Integrable U (σ (m+2)) := YJ.residual_int hm β x
  obtain ⟨hj,ha,hb'⟩ := read hk hz hf hr hd hd' hl hl' hs hG hg hb hx ht ht' hw
  have hT := variable_geometry hk hz hr hl hl' hd' hG hb hx ht
  have hd₀ : Tendsto (fun j => C*(l j*d j)) atTop (𝓝 0) := by
    simpa using (hl'.mul hd').const_mul C
  have hbound : ∀ᶠ j in atTop, PR.Solid (W j) ∧ volume.real (W j) ≤ volume.real Y+1 := by
    have ht' := hT.2.1.add hd₀
    rw [add_zero] at ht'
    filter_upwards [hw,hT.2.2,ht'.eventually_lt_const (lt_add_one _)] with j hw' hT' hj'
    have h₁ := (le_abs_self _).trans ((QD.volume_delta hw'.1.compact hT'.1.compact).trans
      ((div_le_iff₀ (hp j)).mp hw'.2.2.1))
    exact ⟨hw'.1,(sub_le_iff_le_add'.mp h₁).trans hj'.le⟩
  have hneg := YQ.negative hn hs hd hd' hl hl' (ZW.automatic hk hr hd hd' hl hl' hs hG hE he)
    (hG.mono fun _ h => h.1) hg hb hbound (X:=X) (hw.mono fun _ h => h.2.2.2)
  obtain ⟨hm₀,heq⟩ := bridge (b:=YJ.joint s Y F) hn hs hp hk.pos
    (XU.peak_limit hk hr hl hl' hs hG) (hG.mono fun _ h => h.1)
    (hg.mono fun _ h => h.1) hi hj ha hb' hneg
  have hu := YF.convergence_fixed hn hs hc hi hbal hj hm₀
  rw [heq,←hu]
  change Tendsto _ _ _ ↔ _ ∧ Tendsto _ _ (𝓝 (YJ.fitScore s Y F β x))
  constructor
  · intro h
    have hh := h.add (hm₀.const_mul c)
    rw [mul_zero,add_zero] at hh
    have hlower : YJ.fitScore s Y F β x ≤ YJ.joint s Y F := by
      refine ge_of_tendsto hh ?_
      filter_upwards [hj] with j hv
      have hle := integral_mono (YJ.dual_int hi hv (m+2) s c) (YH.fee_int hn hs hi hv)
        (fun _ => (YJ.scalar hn hs hc _ _).1)
      rw [YJ.dual_value hi hv] at hle
      have hb' : YJ.Balance (m+2) s c (YJ.plus (σ (m+2)) U) (YJ.minus (σ (m+2)) U) := hbal
      exact (YJ.score_eq hn hs (YJ.plus_nn _ _) (YJ.minus_nn _ _) hc hb').trans_le
        (sub_le_iff_le_add.mp hle)
    have hf' := le_antisymm hlower (YJ.joint_le hm hs _ _)
    exact ⟨hf',by rw [hf'];exact h⟩
  rintro ⟨h₁,h₂⟩
  rwa [h₁] at h₂

end Planar.YN
