import KYCompact
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.KY
open Planar.JD Planar.JD.Product

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {D : Data μ E} {J : ℕ → Data μ E} {L : ℕ → Test Ω} {l : Test Ω}
  {a : ℕ → ℝ}

/-- The pairing operator need only converge strongly at each support
function. No common operator norm or uniform convergence is needed. -/
structure Vary (J : ℕ → Data μ E) (D : Data μ E) : Prop where
  anchor : Tendsto (fun j => (J j).e) atTop (𝓝 D.e)
  weight : Tendsto (fun j => (J j).r) atTop (𝓝 D.r)
  translation : ∀ z, Tendsto (fun j => (J j).S z) atTop (𝓝 (D.S z))
  support : ∀ f, Support f → Tendsto (fun j => (J j).Q f) atTop (𝓝 (D.Q f))

theorem fixed (D : Data μ E) : Vary (fun _ => D) D :=
  ⟨tendsto_const_nhds,tendsto_const_nhds,fun _ => tendsto_const_nhds,
    fun _ _ => tendsto_const_nhds⟩

theorem Vary.comp (h : Vary J D) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Vary (J ∘ φ) D :=
  ⟨h.anchor.comp hφ.tendsto_atTop,h.weight.comp hφ.tendsto_atTop,
    fun z => (h.translation z).comp hφ.tendsto_atTop,
    fun f hf => (h.support f hf).comp hφ.tendsto_atTop⟩

theorem linear_contact {x : ℝ} (h : D.Valid l x) {f : C(E,ℝ)}
    (hf : ∀ c : ℝ, Support (c • f)) :
    -D.pairing l f = x*f D.e := by
  have hp := h.2.2 _ (hf 1)
  have hm := h.2.2 _ (hf (-1))
  simp only [map_smul,ContinuousMap.smul_apply,smul_eq_mul] at hp hm
  linarith

theorem WeakStar.vary (hw : WeakStar μ L l) (hd : Vary J D)
    (hv : ∀ᶠ j in atTop, (J j).Valid (L j) (a j)) :
    ∃ x, Tendsto a atTop (𝓝 x) ∧ D.Valid l x := by
  have hp (f : C(E,ℝ)) (hf : Support f) :
      Tendsto (fun j => (J j).pairing (L j) f) atTop (𝓝 (D.pairing l f)) :=
    hd.weight.mul (hw.moving (hd.support f hf))
  have he (f : C(E,ℝ)) :
      Tendsto (fun j => f (J j).e) atTop (𝓝 (f D.e)) :=
    (f.continuous.tendsto _).comp hd.anchor
  obtain ⟨f,hf,hlin⟩ := linear_unit D.ne
  have hx : Tendsto a atTop (𝓝 (-D.pairing l f)) := by
    have ht := he f
    rw [hf] at ht
    have h := (hp f (by simpa using hlin 1)).neg.div ht one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hv,ht.eventually (lt_mem_nhds zero_lt_one)] with j hj hj'
    rw [Pi.div_apply,linear_contact hj hlin,mul_div_cancel_right₀ _ hj'.ne']
  refine ⟨_,hx,fun z => ?_,ge_of_tendsto hx (hv.mono fun _ hj => hj.2.1),fun g hg => ?_⟩
  · have ht := hw.moving (hd.translation z)
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
      (hv.mono fun j hj => (hj.1 z).symm))
  · exact ge_of_tendsto ((hp g hg).add (hx.mul (he g)))
      (hv.mono fun j hj => hj.2.2 g hg)

theorem polar_extract [IsFiniteMeasure μ] [IsSeparable μ] (hd : Vary J D)
    (hv : ∀ᶠ j in atTop, (J j).Valid (L j) (a j)) :
    ∃ (φ : ℕ → ℕ) (l : Test Ω) (x : ℝ), StrictMono φ ∧ WeakStar μ (L ∘ φ) l ∧
      Tendsto (a ∘ φ) atTop (𝓝 x) ∧ D.Valid l x := by
  obtain ⟨φ,l,hφ,hw⟩ := extract (μ:=μ) L
  obtain ⟨x,hx,hv'⟩ := hw.vary (hd.comp hφ) (a:=a ∘ φ)
    (hφ.tendsto_atTop.eventually hv)
  exact ⟨φ,l,x,hφ,hw,hx,hv'⟩

/-- The equality at the limiting reference support follows from the
vanishing scaled slack. The supports may vary, provided their weighted
lifts converge in L¹. No estimate on their rate enters the proof. -/
theorem WeakStar.contact (hw : WeakStar μ L l) {x : ℝ} (ha : Tendsto a atTop (𝓝 x))
    {p : ℕ → C(E,ℝ)} {q : C(E,ℝ)} {δ : ℕ → ℝ}
    (hp : Tendsto (fun j => D.Q (p j)) atTop (𝓝 (D.Q q)))
    (hδ : Tendsto δ atTop (𝓝 0)) (hpos : ∀ j, 0 < δ j)
    (hs : Tendsto (fun j => D.slack (p j) (δ j) (L j) (a j)) atTop (𝓝 0)) :
    D.pairing l q + x = 0 := by
  have ht := (hs.sub ((hw D.W).const_mul D.r)).mul hδ
  rw [mul_zero] at ht
  refine tendsto_nhds_unique (((hw.moving hp).const_mul D.r).add ha) ?_
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  rw [Data.slack,add_sub_cancel_left,div_mul_cancel₀ _ (hpos j).ne']
  rfl

end Planar.KY

