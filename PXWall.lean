import PXLimit

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ}
  {w : Ω → ℝ} {U V K : Set (Space 2)} {C : Set KG.E} {ω : Ω}
  {x : Space 2} {z : KG.E} {k : ℝ}

theorem wall_profile (S : KG.Profile A) (z : KG.E) :
    wallCost A z = size S 1 * max z.1 0-size S 0 * min z.1 0 := by
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      KG.length A (S.left+S.width*t) = size S t := by
    have hx : Prod.mk (S.left+S.width*t) ⁻¹' A = Icc (-S.lo t) (S.hi t) := Set.ext (S.slice t ht)
    rw [KG.length,hx,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr (S.edge t ht)),
      sub_neg_eq_add,size]
  have hl := h 0 (left_mem_Icc.mpr zero_le_one)
  have hr := h 1 (right_mem_Icc.mpr zero_le_one)
  simp only [mul_zero,add_zero,mul_one] at hl hr
  rw [wallCost,(range_eq (KL.upper S)).1,(range_eq (KL.upper S)).2]
  exact congrArg₂ (· - ·) (congrArg (· * max z.1 0) hr) (congrArg (· * min z.1 0) hl)

theorem wall_vertical (hd : 0≤d) (z : KG.E) :
    wallCost (vertical d) z = d*max z.1 0-d*min z.1 0 := by
  have hx : Prod.fst '' vertical d = {0} := by
    ext t
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (vertical_mem.mp hv).1
    intro ht
    have he : t=0 := ht
    subst t
    exact ⟨0,vertical_mem.mpr ⟨rfl,le_rfl,hd⟩,rfl⟩
  have hy : Prod.mk 0 ⁻¹' vertical d = Icc 0 d := by
    ext t
    simp [vertical]
  rw [wallCost,LP.right,LP.left,hx,csSup_singleton,csInf_singleton,KG.length,hy,
    Real.volume_real_Icc,sub_zero,max_eq_left hd]

theorem wedge_image (e : KG.E ≃L[ℝ] Space 2) (z : KG.E) (n : ℕ) :
    LH.Body (e '' wedge z n) := by
  have h := wedge_body z n
  exact ⟨h.compact.image e.continuous,h.convex.linear_image e.toLinearEquiv.toLinearMap,
    h.nonempty.image _⟩

theorem pull_limit (hP : LH.Body P) (a : Space 2) (he : MeasurePreserving e volume volume)
    (z : KG.E) :
    Tendsto (fun n => 2*mixed (e '' wedge z n) P-2*mixed (e '' wedge 0 n) P)
      atTop (𝓝 (wallCost (e ⁻¹' move a P) z)) := by
  have h (u : KG.E) (n : ℕ) :
      KL.mixed (wedge u n) (e ⁻¹' move a P) = mixed (e '' wedge u n) P := by
    have hh := LH.pull (wedge_image e u n) (move_body hP a) he
    rwa [preimage_image_eq _ e.injective,move_mixed] at hh
  simp_rw [← h]
  exact wall_limit ((move_body hP a).pre e) z

variable {e₀ : KG.E ≃L[ℝ] Space 2}

theorem wall_contact (hX : LH.Body X) (hx : x∈X) (hP : LH.Body P)
    (hs : M.surface e₀ (move x X)) (hw : Weight μ w R) (hp : M.test e₀ w P)
    (hc : ∀ᵐ ω ∂μ, 0<M.obs (e₀ ⁻¹' move x X) ω → w ω ≤ k)
    (he : MeasurePreserving e volume volume) (a : Space 2) (hz : z∈e ⁻¹' move x X) :
    wallCost (e ⁻¹' move a P) z ≤ k*wallCost (e ⁻¹' X) z := by
  have hk := move_body hX x
  have hl := pull_limit hX 0 he z
  rw [show move 0 X=X by simp [move]] at hl
  refine le_of_tendsto_of_tendsto' (pull_limit hP a he z) (hl.const_mul k) ?_
  intro n
  have h₀ : (0:KG.E)∈ e ⁻¹' move x X := by simpa using move_mem hx
  have h : e '' wedge z n ⊆ e '' wedge 0 n + move x X := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨v,hv,y,hy,rfl⟩ := wedge_cover (hk.pre e) h₀ hz n hu
    rw [map_add]
    exact Set.add_mem_add (mem_image_of_mem _ hv) hy
  have ht := contact_difference hk hs hw hp hc (wedge_image e 0 n) (wedge_image e z n)
    (image_mono (wedge_inc z n)) h
  rwa [move_mixed,move_mixed] at ht

end Planar.PX
