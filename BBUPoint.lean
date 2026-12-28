import BBUHeight
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBU
open ND BBG Dimension Ref HG BAV NP
variable {n : ℕ} {s c d y r t a b z u v w ε η ρ δ X : ℝ} {K P W A : Set (Space n)}
  {x p : Space n} {f g : Space n → ℝ}

variable {F : ℝ → Space n → ℝ} {D : ℕ → ℝ}

theorem functions (n : ℕ) (ε r t : ℝ) :
    Continuous (fun p : ℝ × ℝ => extra n ε p.1 r t p.2) ∧
    Continuous (fun p : ℝ × ℝ => miss n ε p.1 r t p.2) := by
  have h : Continuous (fun p : ℝ × ℝ => extra n ε p.1 r t p.2) := by
    unfold extra cone inc
    fun_prop
  refine ⟨h,h.add ?_⟩
  unfold inc
  fun_prop

set_option maxHeartbeats 600000 in
theorem pointwise (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1) (he : ε<η)
    (hf : Realizes s (cut n ε) (cut n η) (mark n ε) F)
    (hr : 0<r) (ht : 0<t) (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0)) (hy : 0<y) :
    let W := fun j => shape n ε η r t (D j)
    let z := fun j => D j • mark n ε
    let k := BBX.area n ε*(η-ε)
    Tendsto (fun j => BBD.pos s (F (D j)) (W j) (z j) (D j) y) atTop
      (𝓝 (k*(XT.w n s y*BBY.plus n r t (T s y)⁻¹))) ∧
    Tendsto (fun j => BBD.neg s (F (D j)) (W j) (z j) (D j) y) atTop
      (𝓝 (k*(XT.w n s y*BBY.minus n r t (T s y)⁻¹))) := by
  intro W z k
  have h₁ : Tendsto (fun j => T s y+D j) atTop (𝓝 (T s y)) := by
    simpa only [add_zero] using hD.const_add (T s y)
  have h₂ : Tendsto (fun j => (D j*(η-ε),(T s y+D j)⁻¹)) atTop (𝓝 (0,(T s y)⁻¹)) := by
    simpa only [zero_mul] using (hD.mul_const (η-ε)).prodMk_nhds (h₁.inv₀ (T_pos s hy).ne')
  have hp := ((h₁.pow n).const_mul (Real.exp (-y))).mul_const (η-ε)
  have h₃ := hp.mul (((functions n ε r t).1.tendsto _).comp h₂)
  have h₄ := hp.mul (((functions n ε r t).2.tendsto _).comp h₂)
  simp only [Function.comp_apply,Pi.mul_apply,(coefficients hn ht ε r (T s y)⁻¹).1,
    (coefficients hn ht ε r (T s y)⁻¹).2] at h₃ h₄
  have h₅ := (safe hε.2 he hr ht hd hD).mono fun j hj =>
    formula hn hε hη he hf (hd j) hj hy
  constructor
  · rw [show k*(XT.w n s y*BBY.plus n r t (T s y)⁻¹) =
        Real.exp (-y)*(T s y)^n*(η-ε)*(BBX.area n ε*BBY.plus n r t (T s y)⁻¹) by
          unfold k XT.w;ring]
    exact h₄.congr' (h₅.mono fun _ hj => hj.1.symm)
  rw [show k*(XT.w n s y*BBY.minus n r t (T s y)⁻¹) =
      Real.exp (-y)*(T s y)^n*(η-ε)*(BBX.area n ε*BBY.minus n r t (T s y)⁻¹) by
        unfold k XT.w;ring]
  exact h₃.congr' (h₅.mono fun _ hj => hj.2.symm)

end Planar.BBU
