import FSEquality

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

theorem zero_free (hf : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    FP.dist s f=0 ↔ V.errorV s f=0 :=
  (FL.zero_iff hf hn hs).trans (V.zero_dist hf hn hs)

variable {F : ℕ → Space 1 → ℝ} {E : ℕ → ℝ} (X : ∀ i, Chart s (F i))
  (hE : Tendsto E atTop (𝓝[>] 0)) (hb : ∀ᶠ i in atTop, V.errorV s (F i) ≤ E i)

include X hE hb

theorem saturate
    (hd : Tendsto (fun i => FP.dist s (F i)/E i) atTop (𝓝 ((1+s)/2))) :
    Tendsto (fun i => V.errorV s (F i)) atTop (𝓝[>] 0) ∧
    Tendsto (fun i => V.errorV s (F i)/E i) atTop (𝓝 1) := by
  have hs := (X 0).hs
  have he : Tendsto (fun i => V.errorV s (F i)) atTop (𝓝[>] 0) := by
    have hv : ∀ᶠ i in atTop, 0 < V.errorV s (F i) := by
      filter_upwards [hE.eventually self_mem_nhdsWithin,hd.eventually (lt_mem_nhds (half_pos hs))]
        with i hi hi'
      have hp := (lt_div_iff₀ (show 0 < E i from hi)).mp hi'
      rw [zero_mul] at hp
      have hj : 0 ≤ V.errorV s (F i) := sub_nonneg.mpr ((X i).hf.var_sharp one_pos (one hs)).1
      exact lt_of_le_of_ne hj (Ne.symm fun hh => hp.ne' ((zero_free (X i).hf one_pos (one hs)).mpr hh))
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_nhdsWithin_iff.mp hE).1 (hv.mono fun _ hi => hi.le) hb,hv⟩
  refine ⟨he,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    have hh : a*((1+s)/2) < (1+s)/2 := mul_lt_of_lt_one_left (half_pos hs) ha
    have hu := (continuous_const.mul continuous_id : Continuous (fun x : ℝ => a*x)).continuousAt
      (x:=(1+s)/2)
    obtain ⟨B,hB,hB'⟩ := ((hu.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi ((1+s)/2)))).eventually
      (gt_mem_nhds hh) |>.and (show ∀ᶠ x : ℝ in 𝓝[>] ((1+s)/2), (1+s)/2<x from self_mem_nhdsWithin)).exists
    filter_upwards [he.eventually (upper hs B hB'),hE.eventually self_mem_nhdsWithin,
      hd.eventually (lt_mem_nhds hB)] with i hi hi' hi''
    apply (lt_div_iff₀ (show 0<E i from hi')).mpr
    refine lt_of_mul_lt_mul_left ?_ ((half_pos hs).le.trans hB'.le)
    linarith only [hi _ (X i).hf le_rfl,(lt_div_iff₀ (show 0<E i from hi')).mp hi'']
  intro a ha
  filter_upwards [hb,hE.eventually self_mem_nhdsWithin] with i hi hi'
  exact lt_of_le_of_lt ((div_le_one (show 0<E i from hi')).mpr hi) ha

theorem envelope_iff :
    Tendsto (fun i => FP.dist s (F i)/E i) atTop (𝓝 ((1+s)/2)) ↔
    Tendsto (fun i => V.errorV s (F i)/E i) atTop (𝓝 1) ∧
      ∀ δ : ℝ, 0<δ → Tendsto (fun i => (X i).tailCost δ/E i) atTop (𝓝 0) := by
  constructor
  · intro hd
    obtain ⟨he,hq⟩ := saturate X hE hb hd
    have hu := hd.div hq one_ne_zero
    rw [div_one] at hu
    have hl : Tendsto (fun i => FP.dist s (F i)/V.errorV s (F i)) atTop (𝓝 ((1+s)/2)) := by
      refine hu.congr' ?_
      filter_upwards [hE.eventually self_mem_nhdsWithin] with i hi
      exact div_div_div_cancel_right₀ (show 0 < E i from hi).ne' _ _
    refine ⟨hq,?_⟩
    intro δ hδ
    have ht := (necessary X he hl hδ).mul hq
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [he.eventually self_mem_nhdsWithin] with i hi
    exact div_mul_div_cancel₀ (show 0 < V.errorV s (F i) from hi).ne'
  rintro ⟨hq,ht⟩
  have he : Tendsto (fun i => V.errorV s (F i)) atTop (𝓝[>] 0) := by
    have hu := hq.mul (tendsto_nhdsWithin_iff.mp hE).1
    rw [mul_zero] at hu
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · refine hu.congr' ?_
      filter_upwards [hE.eventually self_mem_nhdsWithin] with i hi
      exact div_mul_cancel₀ _ (show 0 < E i from hi).ne'
    filter_upwards [hE.eventually self_mem_nhdsWithin,hq.eventually (lt_mem_nhds zero_lt_one)]
      with i hi hi'
    simpa using (lt_div_iff₀ (show 0 < E i from hi)).mp hi'
  have hh : ∀ δ : ℝ, 0<δ → Tendsto (fun i => (X i).tailCost δ / V.errorV s (F i)) atTop (𝓝 0) := by
    intro δ hδ
    have hu := (ht δ hδ).div hq one_ne_zero
    rw [zero_div] at hu
    refine hu.congr' ?_
    filter_upwards [hE.eventually self_mem_nhdsWithin] with i hi
    exact div_div_div_cancel_right₀ (show 0 < E i from hi).ne' _ _
  have hu := (sufficient X he hh).mul hq
  rw [mul_one] at hu
  refine hu.congr' ?_
  filter_upwards [he.eventually self_mem_nhdsWithin] with i hi
  exact div_mul_div_cancel₀ (show 0 < V.errorV s (F i) from hi).ne'

end Planar.FS
