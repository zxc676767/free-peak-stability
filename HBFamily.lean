import HBLaw

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HB
open Dimension ND BP BL Ref
variable {n m : ℕ} {s a b c u v t y p : ℝ} {x : Space (m+1)}

theorem poly_eq (m : ℕ) (c t : ℝ) :
    FG.poly m (1/((m+2:ℕ):ℝ)) 0 (fun _ => 0) c t = (t+c)*t^(m+1) := by
  have hp : (↑(m+2:ℕ):ℝ) ≠ 0 := by positivity
  simp only [FG.poly,mul_div_cancel₀ _ hp,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,one_mul]
  rw [pow_succ t (m+1)]
  ring

theorem limit {s : ℝ} (hs : 0 < 1 + ((m+2:ℕ):ℝ)*s) :
    Tendsto (fun c => V.errorV s (lawFn (m+1) s c)/c^2) (𝓝[>] 0) (𝓝 ((1/((m+2:ℕ):ℝ))^2)) := by
  rw [← sub_zero ((1/((m+2:ℕ):ℝ))^2)]
  apply FG.expansion hs _ _ 1 (fun _ => 0) (lawFn (m+1) s)
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc' := (show 0 < c from hc).le
  obtain ⟨hf,_,hl⟩ := law hs hc'
  refine ⟨hf,fun y hy => ?_⟩
  rw [hl y hy,box_vol (m+1) hc' (T_pos s hy).le,one_mul,poly_eq]

/-- A plateau in just one coordinate, on the positive orthant. -/
theorem family (m : ℕ) {s : ℝ} (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∃ f : ℝ → Space (m+2) → ℝ,
      (∀ c : ℝ, 0 ≤ c → Law s (f c) ∧ M (f c)=1/(FG.J (m+2) s 0+c*FG.J (m+1) s 0) ∧
        ∀ y>0, level (f c) y = box (m+1) c (T s y)) ∧
      Tendsto (fun c => V.errorV s (f c)/c^2) (𝓝[>] 0) (𝓝 ((1/((m+2:ℕ):ℝ))^2)) :=
  ⟨lawFn (m+1) s,fun _ hc => law hs hc,limit hs⟩

end Planar.HB
