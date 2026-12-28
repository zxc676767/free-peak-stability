import BELShift
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEL
open Dimension ND NP NJ OP OQ Ref
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
    {s r t y ε : ℝ} {f : Space (m+2) → ℝ}
    {U W : ℕ → Set (Space (m+2))} {Z : ℕ → Space (m+2)}
    {F : ℕ → Space (m+2) → ℝ} {D : ℕ → ℝ}

structure Fits (s : ℝ) (X : Set (Space (m+2))) (z : Space (m+2)) (r ε : ℝ)
    (f : Space (m+2) → ℝ) : Prop where
  law : Law s f
  budget : V.errorV s f∈Ioo 0 ε
  ratio : |FP.dist s f/Real.sqrt (V.errorV s f)-r|≤ε
  summit : 0∈level f 0
  tiny : level f 0⊆closedBall 0 ε
  solid : PR.Solid (level f 0)
  layers : ∀ y≥0, level f y=T s y • NJ.center X z+level f 0

theorem fit (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : BEY.Sample s X Y z r) (he : 0<ε) :
    ∃ f, Fits s X z r ε f := by
  obtain ⟨P,h₀,ι,hι,l,w,b,hx,hz,hy,hf,hq,rfl⟩ := centered h
  obtain ⟨R,hR⟩ := hy.compact.isBounded.subset_closedBall 0
  obtain ⟨G,d,hG,hd,hb,hl⟩ := BDW.budget hs hx hz hy hf hq
  have hh := (tendsto_nhdsWithin_iff.mp hd).1.mul_const R
  rw [zero_mul] at hh
  have hr := Metric.tendsto_nhds.mp hl ε he
  have h₁ : ∀ᶠ a in 𝓝[>] (0:ℝ), 0<a ∧ a<ε :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he))
  obtain ⟨a,⟨ha,ha'⟩,hd',hb',hs',hr'⟩ := (h₁.and ((hd.eventually eventually_mem_nhdsWithin).and
    (hb.and ((hh.eventually_lt_const he).and hr)))).exists
  have hd'' : 0<d a := hd'
  obtain ⟨hg,hy',hpeak,_⟩ := hG _ hd''
  refine ⟨G (d a),hg,by rw [hb'];exact ⟨ha,ha'⟩,?_,?_,?_,?_,?_⟩
  · rw [hb']
    rw [Real.dist_eq] at hr'
    exact hr'.le
  · rw [hpeak]
    exact ⟨0,h₀,smul_zero _⟩
  · rw [hpeak]
    rintro _ ⟨x,hxx,rfl⟩
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hd''.le]
    exact (mul_le_mul_of_nonneg_left (by simpa using mem_closedBall.mp (hR hxx) : ‖x‖≤R)
      hd''.le).trans hs'.le
  · rw [hpeak]
    exact solid_scaled hy hd''
  intro y hy
  rw [hy' y hy,hpeak]

end Planar.BEL
