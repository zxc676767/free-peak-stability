import JDSeparate
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JD

open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Signed supports of nonempty compact convex sets in the real dual.
For Euclidean E these are precisely the usual support functions. -/
def Support (f : C(E,ℝ)) : Prop :=
  ∃ K : Set (E →L[ℝ] ℝ), IsCompact K ∧ Convex ℝ K ∧
    ∀ x, (∃ z ∈ K, z x = f x) ∧ ∀ z ∈ K, z x ≤ f x

def Feasible (e : E) (f : C(E,ℝ)) := Support f ∧ f e ≤ 1

variable {f g : C(E,ℝ)} {e : E}

theorem Support.add (hf : Support f) (hg : Support g) : Support (f+g) := by
  obtain ⟨K,hK,hk,hf⟩ := hf
  obtain ⟨T,hT,ht,hg⟩ := hg
  refine ⟨K+T,hK.add hT,hk.add ht,fun x => ?_⟩
  constructor
  · obtain ⟨z,hz,hz'⟩ := (hf x).1
    obtain ⟨w,hw,hw'⟩ := (hg x).1
    exact ⟨z+w,mem_add.mpr ⟨z,hz,w,hw,rfl⟩,congrArg₂ (·+·) hz' hw'⟩
  · intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
    exact add_le_add ((hf x).2 _ hu) ((hg x).2 _ hv)

theorem Support.scale (hf : Support f) {c : ℝ} (hc : 0 ≤ c) : Support (c • f) := by
  obtain ⟨K,hK,hk,hf⟩ := hf
  refine ⟨c • K,hK.smul c,hk.smul c,fun x => ?_⟩
  constructor
  · obtain ⟨z,hz,hz'⟩ := (hf x).1
    exact ⟨c • z,mem_smul_set.mpr ⟨z,hz,rfl⟩,congrArg (c*·) hz'⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_smul_set.mp hz
    exact mul_le_mul_of_nonneg_left ((hf x).2 _ hu) hc

theorem support_linear (z : E →L[ℝ] ℝ) : Support (⟨z,z.continuous⟩ : C(E,ℝ)) := by
  refine ⟨{z},isCompact_singleton,convex_singleton _,fun x => ⟨⟨z,rfl,rfl⟩,?_⟩⟩
  intro y hy
  obtain rfl := mem_singleton_iff.mp hy
  exact le_rfl

theorem zero_feasible (e : E) : Feasible e 0 :=
  ⟨support_linear 0,zero_le_one⟩

theorem linear_unit (he : e ≠ 0) :
    ∃ f : C(E,ℝ), f e = 1 ∧ ∀ c : ℝ, Support (c • f) := by
  obtain ⟨z,hz⟩ := geometric_hahn_banach_point_point (Ne.symm he)
  rw [map_zero] at hz
  let w := (z e)⁻¹ • z
  refine ⟨⟨w,w.continuous⟩,inv_mul_cancel₀ hz.ne',fun c => ?_⟩
  exact support_linear (c • w)

theorem Feasible.mix (hf : Feasible e f) (hg : Feasible e g)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : c+d=1) :
    Feasible e (c • f+d • g) := by
  refine ⟨(hf.1.scale hc).add (hg.1.scale hd),?_⟩
  change c*f e+d*g e ≤ 1
  nlinarith [mul_le_mul_of_nonneg_left hf.2 hc,mul_le_mul_of_nonneg_left hg.2 hd]

def Polar (e : E) (L : C(E,ℝ) →ₗ[ℝ] ℝ) (a : ℝ) :=
  0 ≤ a ∧ ∀ f, Support f → 0 ≤ L f + a*f e

variable {L : C(E,ℝ) →ₗ[ℝ] ℝ} {a : ℝ}

theorem Polar.maximum (ha : Polar e L a) (he : e ≠ 0) :
    IsGreatest {x | ∃ f, Feasible e f ∧ -L f = x} a := by
  obtain ⟨u,hu,hs⟩ := linear_unit he
  have hu' : Support u := by simpa using hs 1
  have h₁ := ha.2 u hu'
  have h₂ := ha.2 _ (hs (-1))
  simp [hu] at h₁ h₂
  refine ⟨⟨u,⟨hu',hu.le⟩,by linarith⟩,?_⟩
  rintro x ⟨v,hv,rfl⟩
  nlinarith [ha.2 v hv.1,mul_le_mul_of_nonneg_left hv.2 ha.1]

theorem ray {u v : ℝ} (h : ∀ c : ℝ, 0 ≤ c → v ≤ c*u) : 0 ≤ u := by
  by_contra! hu
  have hn : 0 < -u := neg_pos.mpr hu
  have ht := h ((|v|+1)/(-u)) (by positivity)
  rw [div_neg,neg_mul,div_mul_cancel₀ _ hu.ne] at ht
  linarith [neg_le_abs v]

/-- The anchoring multiplier comes from a genuine singleton support,
even when the feasible comparisons need not be positive. -/
theorem polar_of_bound (he : e ≠ 0) {m : ℝ}
    (h : ∀ f, Feasible e f → m ≤ L f) : ∃ a, Polar e L a := by
  obtain ⟨u,hu,hs⟩ := linear_unit he
  refine ⟨-L u,ray (v:=m) ?_,fun f hf => ray (v:=m) ?_⟩
  · intro c hc
    have h' := h _ (show Feasible e ((-c) • u) from ⟨hs _,by simp [hu]; linarith⟩)
    simpa [map_smul] using h'
  · intro c hc
    have h' := h _ (show Feasible e (c • (f+(-f e) • u))
      from ⟨(hf.add (hs _)).scale hc,by simp [hu]⟩)
    simp only [map_smul,map_add,smul_eq_mul] at h'
    exact h'.trans_eq (by ring)

end Planar.JD

