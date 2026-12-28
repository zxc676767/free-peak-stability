import IBFJoint
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IBF
open Dimension NP NJ KY LD
variable {n : ℕ} {A B K : Set (Space n)} {p x y : Space n}
  {a b t u : ℝ} {ℓ : Dual n} {ω : Dir n}

variable {D : Set (Dual n)}

private theorem cut_inter (hc : Convex ℝ K) (hp : p∈K) (ha : a∈Ioc (0:ℝ) 1)
    (D : Set (Dual n)) (A : Set (Space n)) :
    patch K p D ∩ (A ∩ cut p a '' K) =
      cut p a '' (patch K p D ∩ cut p a ⁻¹' A) := by
  rw [inter_comm A,← inter_assoc,← cut_patch_eq hc hp ha]
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hx⟩
    exact ⟨y,⟨hy,hx⟩,rfl⟩
  rintro ⟨y,⟨hy,hx⟩,rfl⟩
  exact ⟨⟨y,hy,rfl⟩,hx⟩

private theorem scaling_closed (hn : 0<n) (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hp : p∈K) (ha : a∈Ioc (0:ℝ) 1) (hD : IsClosed D) (hA : IsClosed A) :
    zeroMass K p (nu K 0 ⁻¹' D ∩ (point K ⁻¹' A ∩ xi K p ⁻¹' Iic a)) =
      ENNReal.ofReal (a^(n-1)) * zeroMass K p
        (nu K 0 ⁻¹' D ∩ point K ⁻¹' (cut p a ⁻¹' A)) := by
  have h := (patch_compact hk.compact h₀ hD p).inter_right
    (hA.preimage (cut_continuous p a))
  have hs : patch K p D ∩ cut p a ⁻¹' A ⊆ patch K p D := inter_subset_left
  have hs' := (Set.image_mono hs).trans (cut_patch hk.convex hp ⟨ha.1.le,ha.2⟩)
  have he : xi K p ⁻¹' Iic a = point K ⁻¹' (cut p a '' K) :=
    Set.ext fun _ => xi_le hk h₀ hp ha.1.le
  rw [zero_apply hk h₀,zero_apply hk h₀,he,← preimage_inter,← preimage_inter,
    ← preimage_inter, cut_inter hk.convex hp ha,
    power_measure hn hk h₀ (h.image (cut_continuous p a)) (hs'.trans (patch_surf _ _ _)),
    power_measure hn hk h₀ h (hs.trans (patch_surf _ _ _)),
    cone_cut_mass_sub hn hk.convex hp h hs ha,
    ← ENNReal.ofReal_mul (pow_nonneg ha.1.le _),mul_left_comm]

private theorem ext_marked {μ ν : Measure (Dual n × Space n)} [IsFiniteMeasure μ]
    (h : ∀ (D : Set (Dual n)) (A : Set (Space n)), IsClosed D → IsClosed A →
      μ (D ×ˢ A) = ν (D ×ˢ A)) : μ = ν := by
  apply ext_of_generate_finite _ _ (isPiSystem_isClosed.prod isPiSystem_isClosed)
  · rintro _ ⟨D,hD,A,hA,rfl⟩
    exact h D A hD hA
  · simpa using h univ univ isClosed_univ isClosed_univ
  symm
  refine generateFrom_eq_prod ?_ ?_ ?_ ?_
  · rw [BorelSpace.measurable_eq (α := Dual n), borel_eq_generateFrom_isClosed]
  · rw [BorelSpace.measurable_eq (α := Space n), borel_eq_generateFrom_isClosed]
  · exact ⟨fun _ => univ,fun _ => isClosed_univ, iUnion_const _⟩
  · exact ⟨fun _ => univ,fun _ => isClosed_univ, iUnion_const _⟩

/-- The entire marked boundary law below level a is obtained from the zero stratum
by contracting the spatial mark about p and retaining the normal mark. -/
theorem scaling (hn : 0<n) (hk : PR.Solid K) (h₀ : 0∈interior K)
    (hp : p∈K) (ha : a∈Ioc (0:ℝ) 1) :
    ((zeroMass K p).restrict (xi K p ⁻¹' Iic a)).map (fun ω => (nu K 0 ω, point K ω)) =
      ENNReal.ofReal (a^(n-1)) •
        (zeroMass K p).map (fun ω => (nu K 0 ω,cut p a (point K ω))) := by
  haveI := zero_finite hn hk h₀ p
  have hm := (OP.meas_nu hk h₀).mono' (zero_ac K p)
  have hq := point_continuous hk h₀
  have hj := hm.prodMk hq.measurable.aemeasurable
  have hj' := hm.prodMk ((cut_continuous p a).comp hq).measurable.aemeasurable
  simp only [Function.comp_def] at hj'
  apply ext_marked
  intro D A hD hA
  have hm' := hD.measurableSet.prod hA.measurableSet
  rw [Measure.map_apply_of_aemeasurable hj.restrict hm',Measure.restrict_apply'
      (measurableSet_Iic.preimage (xi_measurable hk h₀ hp)),Measure.smul_apply,
      Measure.map_apply_of_aemeasurable hj' hm',smul_eq_mul]
  change zeroMass K p ((nu K 0 ⁻¹' D ∩ point K ⁻¹' A) ∩ xi K p ⁻¹' Iic a) = _
  rw [inter_assoc]
  exact scaling_closed hn hk h₀ hp ha hD hA


theorem cut_gauge (ha : 0≤a) (K : Set (Space n)) (p x : Space n) :
    gauge (center K p) (cut p a x - p) = a * gauge (center K p) (x-p) := by
  have he : cut p a x - p = a • (x-p) := by
    rw [cut,sub_smul,one_smul,smul_sub]
    abel
  rw [he, gauge_smul_of_nonneg ha, smul_eq_mul]

/-- At almost every starting direction the same normalized functional is
the unique support after every positive contraction, simultaneously. -/
theorem cut_normal (hk : PR.Solid K) (h₀ : 0∈interior K) (hp : p∈K) :
    ∀ᵐ ω ∂σ n, nu K 0 ω p = 1 → ∀ a ∈ Ioc (0:ℝ) 1, ∀ m : Dual n,
      (m ∈ bodyPolar K ∧ m (cut p a (point K ω))=1) ↔ m=nu K 0 ω := by
  filter_upwards [normal_ae (prof hk h₀)] with ω hn
  have ht (m : Dual n) : Contact (prof hk h₀) ω m ↔
      m ∈ bodyPolar K ∧ m (point K ω)=1 := by
    change (m ∈ bodyPolar (center K 0) ∧ OP.reach (center K 0) ω.1 * m ω.1=1) ↔ _
    rw [OP.center_id,point,map_smul,smul_eq_mul]
  rw [show nu K 0 ω=normal (prof hk h₀) ω from dif_pos ⟨hk,h₀⟩]
  intro h a ha m
  constructor
  · rintro ⟨hm,he⟩
    apply hn.2
    refine (ht _).mpr ⟨hm,?_⟩
    rw [cut,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
    have h₁ := mul_le_mul_of_nonneg_left (hm _ hp) (sub_nonneg.mpr ha.2)
    refine (hm _ (point_mem hk h₀ ω)).antisymm (le_of_not_gt ?_)
    intro h₂
    linarith only [he,h₁,mul_lt_mul_of_pos_left h₂ ha.1]
  rintro rfl
  obtain ⟨hm,he⟩ := (ht _).mp hn.1
  exact ⟨hm,by simp [cut,h,he]⟩

end Planar.IBF
