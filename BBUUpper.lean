import BBUPoint
import BBUMajor
import BBYResult
import BBDLimit
import BBWInf
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBU
open ND BBG Dimension Ref HG BAV NP
variable {n : ℕ} {s c d y r t a b z u v w ε η ρ δ X : ℝ} {K P W A : Set (Space n)}
  {x p : Space n} {f g : Space n → ℝ}

variable {F : ℝ → Space n → ℝ} {D : ℕ → ℝ}


set_option maxHeartbeats 900000 in
theorem upper (hs : 0<1+(n:ℝ)*s) (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1) (he : ε<η)
    (hf : Realizes s (cut n ε) (cut n η) (mark n ε) F)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0)) :
    ∀ c : ℝ, BBX.marked n s ε η/(2*volume.real (cut n ε)) < c →
    ∀ᶠ j in atTop, FP.dist s (F (D j))/D j < c := by
  obtain ⟨r,hr,t,ht,_,_,h₁,h₂⟩ := BBY.choose hn hs
  let W := fun j => shape n ε η r t (D j)
  let p := fun j => D j • mark n ε
  let k := BBX.area n ε*(η-ε)
  let P := fun y => k*(XT.w n s y*BBY.plus n r t (T s y)⁻¹)
  let Q := fun y => k*(XT.w n s y*BBY.minus n r t (T s y)⁻¹)
  have hsafe := safe hε.2 he hr ht hd hD
  have hW : ∀ᶠ j in atTop, PR.Solid (W j) ∧ 0∈W j ∧ volume.real (W j) ≤ volume.real (box n) :=
    hsafe.mono fun _ h => valid hn hε h
  have hG : ∀ᶠ j in atTop, Law s (F (D j)) :=
    Eventually.of_forall fun j => (hf _ (hd j)).1
  have hm := BBZ.peak_marked hn hs (cut_solid hn hε) (cut_solid hn hη) hd hD hf
  have hJ := FG.J_pos hs
  have hV := (cut_solid hn hε).pos
  have hp {y : ℝ} := pointwise (y:=y) hn hε hη he hf hr ht hd hD
  have hP : (∫ y in Ioi 0, P y) = k*(FG.J n s 0*IDE.score n s 0 1 1/2) := by
    unfold P
    rw [integral_const_mul,h₁]
  have hQ : (∫ y in Ioi 0, Q y) = k*(FG.J n s 0*IDE.score n s 0 1 1/2) := by
    unfold Q
    rw [integral_const_mul,h₂]
  intro c hc
  refine BBD.upper (G:=F ∘ D) (p:=p) (P:=P) (Q:=Q) (C:=factor n ε η r t)
    hn hs hG hW hd hD (inv_pos.mpr (mul_pos hV hJ)) hm
    (fun y hy => (hp hy).1) (fun y hy => (hp hy).2)
    (hsafe.mono fun j h _ hy => dominate hn hε hη he hf hr ht (hd j) h hy) hP hQ c ?_
  refine lt_of_eq_of_lt ?_ hc
  rw [(BBX.scales hn hs hε.1 he).1]
  unfold k
  field_simp
  ring

end Planar.BBU

