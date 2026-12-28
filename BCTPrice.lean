import BCLCost

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCT
open BCL YH ICZ
variable {n : ℕ} {s c : ℝ}

/-- A global upper supporting line at each point suffices for concavity. -/
theorem supported {f d : ℝ → ℝ}
    (hf : ∀ x∈Ioo (-1:ℝ) 1, ∀ y∈Ioo (-1:ℝ) 1, f y ≤ f x+(y-x)*d x) :
    ConcaveOn ℝ (Ioo (-1:ℝ) 1) f := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy u v hu hv hab
  have hz := (convex_Ioo (-1:ℝ) 1) hx hy hu hv hab
  simp only [smul_eq_mul] at hz ⊢
  let z := u*x+v*y
  have he : u*(f z+(x-z)*d z)+v*(f z+(y-z)*d z)=f z := by
    calc
      _ = (u+v)*f z+(u*x+v*y-(u+v)*z)*d z := by ring
      _ = f z := by rw [hab,one_mul,one_mul,show u*x+v*y=z from rfl,sub_self,zero_mul,add_zero]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hf _ hz _ hx) hu)
    (mul_le_mul_of_nonneg_left (hf _ hz _ hy) hv)).trans_eq he

theorem positive_concave (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    ConcaveOn ℝ (Ioo (-1:ℝ) 1) (fun c => price n s (-c)) := by
  apply supported (d:=fun c => -(a n s (-c)-q n s))
  intro x hx y hy
  exact (price_support hn hs (YJ.flip hx) (YJ.flip hy)).trans_eq (by ring)

theorem negative_concave (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (u : ℝ) :
    ConcaveOn ℝ (Ioo (-1:ℝ) 1) (fun c => negPrice n s c u) := by
  by_cases hu : u=0
  · simp only [negPrice,if_pos hu]
    exact supported (d:=fun c => aStar n s c-q n s)
      (fun _ hx _ hy => IDE.star_support hn hs hx hy)
  simp only [negPrice,if_neg hu]
  exact supported (d:=fun c => a n s c-q n s)
    (fun _ hx _ hy => price_support (by omega) hs hx hy)

theorem negative_continuous (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (u : ℝ) :
    ContinuousOn (fun c => negPrice n s c u) (Ioo (-1:ℝ) 1) := by
  by_cases hu : u=0
  · simp only [negPrice,if_pos hu,priceStar]
    exact continuousOn_const.mul (price_cont (by omega) (reduced_pos hn hs))
  simp only [negPrice,if_neg hu]
  exact price_cont (by omega) hs

end Planar.BCT

