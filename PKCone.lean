import JDSupport
import JDRepresent
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PK
open JD
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set (Ω → ℝ)}
  {f u v : Ω → ℝ} {d : ℝ}

structure Cone (μ : Measure Ω) (S : Set (Ω → ℝ)) : Prop where
  int : ∀ f ∈ S, Integrable f μ
  zero : 0 ∈ S
  add : ∀ f ∈ S, ∀ g ∈ S, f+g ∈ S
  scale : ∀ f ∈ S, ∀ t : ℝ, 0≤t → t • f ∈ S

def residual (μ : Measure Ω) (S : Set (Ω → ℝ)) (f : Ω → ℝ) : Set (Lp ℝ 1 μ) :=
  {g | ∃ v ∈ S, ⇑g =ᵐ[μ] f-v}

theorem Cone.convex (h : Cone μ S) (f : Ω → ℝ) : Convex ℝ (residual μ S f) := by
  rintro g ⟨u,hu,hg⟩ l ⟨v,hv,hl⟩ a b ha hb he
  refine ⟨_,h.add _ (h.scale u hu a ha) _ (h.scale v hv b hb),?_⟩
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [Lp.coeFn_smul a g,Lp.coeFn_smul b l,hg,hl] with ω hag hbl hgu hlv
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hag,hbl,hgu,hlv]
  linear_combination f ω * he

def pair (μ : Measure Ω) (l : JD.Test Ω) (u : Ω → ℝ) := ∫ ω, l.f ω * u ω ∂μ

theorem test_int (l : JD.Test Ω) (hf : Integrable f μ) :
    Integrable (fun ω => l.f ω * f ω) μ :=
  hf.bdd_mul l.meas.aestronglyMeasurable ⟨1,fun x => by simpa using l.bd x⟩

theorem Cone.separate [IsFiniteMeasure μ] (h : Cone μ S) (hf : Integrable f μ)
    (hd : ∀ u∈S, d≤∫ ω, |f ω-u ω| ∂μ) :
    ∃ l : JD.Test Ω, d≤pair μ l f ∧ ∀ u∈S, pair μ l u ≤ 0 := by
  obtain ⟨l,hl⟩ := separate_L1 (h.convex f) (d:=d) (by
    rintro g ⟨u,hu,hg⟩
    rw [L1.norm_eq_integral_norm]
    apply (hd u hu).trans_eq
    apply integral_congr_ae
    filter_upwards [hg] with ω hω
    rw [hω,Pi.sub_apply,Real.norm_eq_abs])
  have hh (u) (hu : u∈S) (t : ℝ) (ht : 0≤t) : d≤pair μ l f-t*pair μ l u := by
    have hi := hf.sub (h.int _ (h.scale u hu t ht))
    have he := hl _ ⟨_,h.scale u hu t ht,hi.coeFn_toL1⟩
    rw [JD.Test.eval_eq,integral_congr_ae (EventuallyEq.rfl.mul hi.coeFn_toL1)] at he
    rw [pair,pair,←integral_const_mul,←integral_sub (test_int l hf)
      ((test_int l (h.int u hu)).const_mul _)]
    apply he.trans_eq
    apply integral_congr_ae
    filter_upwards with ω
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨l,by simpa using hh _ h.zero 0 le_rfl,fun u hu => ?_⟩
  apply neg_nonneg.mp
  apply JD.ray (v:=d-pair μ l f)
  intro t ht
  linarith only [hh u hu t ht]
end Planar.PK
