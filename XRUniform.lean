import XRCharges

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XR
open Dimension ND Ref BP BL PR LB LB.Patch
variable {A : Set KG.E} {S : KG.Profile A}
  {s c u t γ η L r B D d β H ρ α δ v p : ℝ} {F : Set E}
  {z x : E} {f : ℝ → E} {m : ℝ → ℝ} {Q : ℝ → Set ℝ} {U V : ℝ → ℝ}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

def margin (S : KG.Profile A) (B : ℝ) :=
  B*(1+S.width+|S.hi 0|+|rise S|)

theorem control (S : KG.Profile A) (hB : 0<B) (hη : |η|≤B)
    (h₀ : |z 0|≤B) (h₁ : |z 1|≤B) : Control S (margin S B) η z := by
  have hw := S.pos
  have h₂ := mul_nonneg hB.le (abs_nonneg (S.hi 0))
  have h₃ := mul_nonneg hB.le (abs_nonneg (rise S))
  have h₄ := mul_nonneg hB.le hw.le
  have he : B≤margin S B := by unfold margin;linarith
  refine ⟨hη.trans he,h₀.trans he,?_,h₁.trans he,?_⟩
  · unfold far margin
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_neg,abs_of_pos hw]
    linarith only [mul_le_mul_of_nonneg_right hη hw.le,h₀,h₂,h₃]
  unfold margin
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul]
  linarith only [h₁,h₄,mul_le_mul_of_nonneg_right hη (abs_nonneg (S.hi 0)),
    mul_le_mul_of_nonneg_left h₀ (abs_nonneg (rise S))]

def reserve (S : KG.Profile A) (p B : ℝ) :=
  B*(adjustment S p 0 + 2*adjustment S p 1)

theorem edge_bound (H : Fine S δ L) (M : Control S B η z) (hp : 0<p)
    {φ : ℝ} (hφ : 0≤φ) :
    S.width*p - δ*reserve S p B - (S.hi 0 + S.hi 1)*φ ≤
      edges S p δ η z φ + p*(S.width-2*η) := by
  have hδ := H.small
  have hl : 0<S.hi 0 := by linarith only [H.low,hδ]
  have hr : 0<S.hi 1 := by linarith only [H.high,hδ]
  have hw := S.pos
  have ha : 0<adjustment S p 0 := by unfold adjustment;positivity
  have hb : 0<adjustment S p 1 := by unfold adjustment;positivity
  have he : S.hi 0*(-adjustment S p 0*z 0) + S.hi 1*(-adjustment S p 1*far S η z) +
      p*(S.width-2*η) = S.width*p := by
    unfold adjustment far
    field_simp
    ring
  have h₀ := mul_le_mul_of_nonneg_left (abs_le.mp M.near).1 (mul_pos hδ ha).le
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp M.far).1 (mul_pos hδ hb).le
  unfold edges reserve
  linarith only [he,h₀,h₁,mul_nonneg hδ.le hφ]

theorem choose {a : ℝ} (S : KG.Profile A) (hl : 0<S.hi 0) (hr : 0<S.hi 1)
    (B : ℝ) (ha : a < S.width*p) :
    ∃ δ L, Fine S δ L ∧ a < S.width*p-δ*reserve S p B := by
  have ht : Tendsto (fun δ : ℝ => S.width*p-δ*reserve S p B) (𝓝[>] 0)
      (𝓝 (S.width*p)) := by
    simpa only [zero_mul,sub_zero] using
      ((show Continuous (fun δ : ℝ => S.width*p-δ*reserve S p B) by fun_prop).tendsto
        0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have ha' : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0<δ := self_mem_nhdsWithin
  have hb' : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ<S.hi 0/2 :=
    (eventually_lt_nhds (half_pos hl)).filter_mono nhdsWithin_le_nhds
  have hc' : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ<S.hi 1/2 :=
    (eventually_lt_nhds (half_pos hr)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hl',hr',hd⟩ :=
    (ha'.and (hb'.and (hc'.and (ht.eventually_const_lt ha)))).exists
  obtain ⟨L,hL⟩ := fine S hδ (by linarith only [hl']) (by linarith only [hr'])
  exact ⟨δ,L,hL,hd⟩

end Planar.XR
