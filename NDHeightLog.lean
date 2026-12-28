import NDHeightFactor

/-! The normalization gives an exact equivalence of concavity on the
two full domains. No conclusion about concavity is assumed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Dimension
variable {n : ℕ} {s t : ℝ} {f : Space n → ℝ}
variable {x y a b q : ℝ}

theorem qIndex_surjective (hs : 0 < s) (hq : 0 < q) : ∃ x < 1+s, qIndex s x = q := by
  let x := 1-s*(q-1)
  have he : qIndex s x = q := by
    rw [qIndex,show 1-x = s*(q-1) by unfold x; ring,mul_div_cancel_left₀ _ hs.ne']
    ring
  exact ⟨x,(qIndex_positive hs).mp (he.symm ▸ hq),he⟩

theorem Density.logL_chord (h : Density s f) (hs : 0 < s)
    (hx : x < 1+s) (hy : y < 1+s) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    a*Real.log (L n s f x)+b*Real.log (L n s f y) ≤ Real.log (L n s f (a*x+b*y)) ↔
    a*Real.log (Pn n (law s f) (qIndex s x))+b*Real.log (Pn n (law s f) (qIndex s y)) ≤
      Real.log (Pn n (law s f) (a*qIndex s x+b*qIndex s y)) := by
  have hz : a*x+b*y < 1+s := convex_Iio (𝕜:=ℝ) (1+s) hx hy ha hb he
  rw [h.logL_normalized hs hx,h.logL_normalized hs hy,h.logL_normalized hs hz,qIndex_affine s x y he]
  have haff := congrArg (fun k => k*(Real.log (prefactor s f)+Real.log (M f))) he
  dsimp only at haff
  constructor
  · intro hh
    linear_combination hh - haff
  · intro hh
    linear_combination hh + haff

theorem Density.logL_iff (h : Density s f) (hs : 0 < s) :
    ConcaveOn ℝ (Iio (1+s)) (fun α => Real.log (L n s f α)) ↔
      ConcaveOn ℝ (Ioi (0:ℝ)) (fun q => Real.log (Pn n (law s f) q)) := by
  constructor
  · intro hl
    refine ⟨convex_Ioi _,?_⟩
    intro u hu v hv a b ha hb he
    obtain ⟨x,hx,rfl⟩ := qIndex_surjective hs hu
    obtain ⟨y,hy,rfl⟩ := qIndex_surjective hs hv
    exact (h.logL_chord hs hx hy ha hb he).mp (hl.2 hx hy ha hb he)
  · intro hp
    refine ⟨convex_Iio _,?_⟩
    intro x hx y hy a b ha hb he
    exact (h.logL_chord hs hx hy ha hb he).mpr
      (hp.2 ((qIndex_positive hs).mpr hx) ((qIndex_positive hs).mpr hy) ha hb he)

theorem analytic_Cn (n : ℕ) (q : ℝ) : AnalyticAt ℝ (fun t => Cn n (t-1)) q := by
  have hp (I : Finset ℕ) : AnalyticAt ℝ (fun t => ∏ j ∈ I, (t-1+(j:ℝ))) q := by
    induction I using Finset.induction_on with
    | empty => simpa using (analyticAt_const (𝕜:=ℝ) (v:=(1:ℝ)) (x:=q))
    | @insert j I hj ih =>
      simp_rw [Finset.prod_insert hj]
      exact ((analyticAt_id.fun_sub analyticAt_const).fun_add analyticAt_const).fun_mul ih
  exact (hp _).fun_div analyticAt_const (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')

theorem Density.Pn_analytic (h : Density s f) (hs : 0 < s) :
    AnalyticOnNhd ℝ (Pn n (law s f)) (Ioi (0:ℝ)) := by
  intro q hq
  have hp : -1 < q-1 := by change 0 < q at hq; linarith
  have he : AnalyticAt ℝ (fun t : ℝ => t-1) q := analyticAt_id.fun_sub analyticAt_const
  exact (analytic_Cn n q).fun_mul ((h.moment_analytic hs _ hp).comp_of_eq' he rfl)

theorem Density.logPn_analytic (h : Density s f) (hs : 0 < s) :
    AnalyticOnNhd ℝ (fun q => Real.log (Pn n (law s f) q)) (Ioi (0:ℝ)) :=
  fun q hq => (Height.log_analytic (h.Pn_pos hs hq)).comp' (h.Pn_analytic hs q hq)

end Planar.Dimension