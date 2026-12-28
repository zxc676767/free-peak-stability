import LDSecant

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open KY
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "dim" => Module.finrank ℝ
local notation "R₊" => Ioi (0 : ℝ)
local notation "S" => sphere (0:E) 1

def rep (K : Profile μ) (ω : S) := (gauge K.body ω.1)⁻¹

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem rep_cont (K : Profile μ) : Continuous (rep K) :=
  ((continuous_gauge K.hc (mem_interior_iff_mem_nhds.mp K.hi)).comp
    continuous_subtype_val).inv₀ (fun ω => (gauge_sphere_pos K.hk K.hi ω).ne')

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem rep_pos (K : Profile μ) (ω : S) : 0 < rep K ω :=
  inv_pos.mpr (gauge_sphere_pos K.hk K.hi ω)

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem rep_ae (K : Profile μ) : K.r =ᵐ[μ.toSphere] rep K := by
  filter_upwards [K.ray] with ω h
  have hi := mem_interior_iff_mem_nhds.mp K.hi
  have hg := (gauge_eq_one_iff_mem_frontier K.hc hi).mpr
    (show K.r ω • ω.1 ∈ frontier K.body from ⟨subset_closure h.2.1,h.2.2⟩)
  rw [gauge_smul_of_nonneg h.1.le,smul_eq_mul] at hg
  rw [rep,← one_div,eq_div_iff (gauge_sphere_pos K.hk K.hi ω).ne']
  exact hg

def term (dual : Bool) (K G H : Profile μ) (ω : S) :=
  linearTerm (dim E) dual (K.r ω) (G.r ω) (H.r ω)

omit [Nontrivial E] in
theorem term_int (dual : Bool) (K G H : Profile μ) :
    Integrable (term dual K G H) μ.toSphere := by
  let f := fun ω : S => linearTerm (dim E) dual (rep K ω) (rep G ω) (rep H ω)
  have hc : Continuous f := by
    unfold f linearTerm
    cases dual
    · simp only [Bool.false_eq_true,if_false]
      exact ((rep_cont K).pow _).mul ((rep_cont G).sub (rep_cont H))
    simp only [if_true]
    exact ((rep_cont K).pow _).mul
      (((rep_cont H).inv₀ (fun ω => (rep_pos H ω).ne')).sub
      ((rep_cont G).inv₀ (fun ω => (rep_pos G ω).ne')))
  apply (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).congr
  filter_upwards [rep_ae K,rep_ae G,rep_ae H] with ω h h₁ h₂
  simp only [term,f,h,h₁,h₂]

omit [Nontrivial E] in
theorem primitive_int (K : Profile μ) :
    Integrable (fun ω => primitive (dim E) (K.r ω)) μ.toSphere := by
  have hc : Continuous (fun ω => primitive (dim E) (rep K ω)) :=
    ((rep_cont K).pow _).div_const _
  apply (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
  filter_upwards [rep_ae K] with ω h
  rw [h]

def closeTo (K : Profile μ) (G : ℕ → Profile μ) :=
  Tendsto (fun j => Metric.hausdorffDist K.body (G j).body) atTop (𝓝 0)

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem close_uniform {K : Profile μ} {G : ℕ → Profile μ} (h : closeTo K G) :
    UniformAE μ.toSphere (fun j => (G j).r) K.r :=
  K.uniform G (Eventually.of_forall norm_eq_of_mem_sphere) h

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem ae_error (dual : Bool) {K : Profile μ} {G H : ℕ → Profile μ}
    (hG : closeTo K G) (hH : closeTo K H) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ j in atTop, ∀ᵐ ω ∂μ.toSphere,
      |primitive (dim E) ((G j).r ω)-primitive (dim E) ((H j).r ω)-
        term dual K (G j) (H j) ω| ≤ ε*|term dual K (G j) (H j) ω| := by
  obtain ⟨η,hη,he⟩ := scalar_modulus (dim E) Module.finrank_pos dual hε
  obtain ⟨m,hm,hm'⟩ := K.lower (Eventually.of_forall norm_eq_of_mem_sphere)
  filter_upwards [close_uniform hG (η*m) (mul_pos hη hm),
    close_uniform hH (η*m) (mul_pos hη hm)] with j hg hh
  filter_upwards [hm',hg,hh,(G j).ray,(H j).ray] with ω hk hg' hh' h₁ h₂
  have hu := mul_le_mul_of_nonneg_left hk hη.le
  exact he _ _ _ (hm.trans_le hk) h₁.1 h₂.1 (hg'.trans hu) (hh'.trans hu)

end Planar.LD

