import ORUnit
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OU
open Dimension NI ND NP NJ OQ ON
variable {n m : ℕ} {A B K D : Set (Space n)} {p : Dual n}
  {X Y Z W : Set (Space (m+2))} {x t a b τ r c : ℝ}

theorem layer_support (hk : PR.Solid K) (hd : PR.Solid D)
    (ht : 0≤t) (hτ : 0<τ) (p : Dual n) :
    supVal (t • K + τ • D) p=t*supVal K p+τ*supVal D p := by
  obtain ⟨a,ha',he,hmax⟩ := sup_bound hk p
  obtain ⟨b,hb',hf,hmax'⟩ := sup_bound hd p
  obtain ⟨_,⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩,hg,hmax''⟩ :=
    sup_bound (solid_mix hk hd t hτ) p
  rw [hg,he,hf,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply le_antisymm (add_le_add (mul_le_mul_of_nonneg_left (hmax _ hx) ht)
    (mul_le_mul_of_nonneg_left (hmax' _ hy) hτ.le))
  have hu : t • a+τ • b ∈ t • K+τ • D :=
    Set.add_mem_add (Set.smul_mem_smul_set ha') (Set.smul_mem_smul_set hb')
  simpa only [map_add,map_smul,smul_eq_mul] using hmax'' _ hu

theorem layer_nested (hk : PR.Solid K) (hz : 0∈K) (hd : PR.Solid D)
    (ha : 0≤a) (hab : a≤b) (hτ : 0<τ) :
    a • K+τ • D ⊆ b • K+τ • D := by
  refine subset_support (solid_mix hk hd _ hτ) (solid_mix hk hd _ hτ) ?_
  intro p
  rw [layer_support hk hd ha hτ,layer_support hk hd (ha.trans hab) hτ]
  have hp := sup_mem hk hz p
  rw [map_zero] at hp
  exact add_le_add (mul_le_mul_of_nonneg_right hab hp) le_rfl

/-- The added body realizes the support velocity up to a multiple of
the base body. The coefficient is the reciprocal of the weight of A. -/
theorem direction (ha : PR.Solid A) (hb : PR.Solid B)
    (hx : x∈Ioo (0:ℝ) 1) (p : Dual n) :
    supVal ((1-x)⁻¹ • B) p = supVal B p - supVal A p +
      supVal (ON.segment A B x) p/(1-x) := by
  have hp := sub_pos.mpr hx.2
  rw [sup_scaled hb (inv_pos.mpr hp),support ha hb (Ioo_subset_Icc_self hx)]
  field_simp
  ring

theorem inner_parameter (hx : x∈Ioo (0:ℝ) 1) (ht : 0≤t) (hτ : 0<τ) :
    x+τ/(t+τ/(1-x))∈Icc (0:ℝ) 1 := by
  have h₁ := sub_pos.mpr hx.2
  have h₂ := add_pos_of_nonneg_of_pos ht (div_pos hτ h₁)
  refine ⟨(add_pos hx.1 (div_pos hτ h₂)).le,?_⟩
  rw [add_comm,←le_sub_iff_add_le,div_le_iff₀ h₂,mul_add,mul_div_cancel₀ _ h₁.ne']
  exact le_add_of_nonneg_left (mul_nonneg h₁.le ht)

/-- Normalization gives the affine chord with parameter x+τ/(t+τ/(1-x)).
The formula includes the endpoint t=0, where the result is B. -/
theorem layer_normalize (ha : PR.Solid A) (hb : PR.Solid B)
    (hx : x∈Ioo (0:ℝ) 1) (ht : 0≤t) (hτ : 0<τ)
    (hk : K=ON.segment A B x) (hd : D=(1-x)⁻¹ • B) :
    (t+τ/(1-x))⁻¹ • (t • K+τ • D) =
      ON.segment A B (x+τ/(t+τ/(1-x))) := by
  subst K D
  have h₁ := sub_pos.mpr hx.2
  have h₂ := add_pos_of_nonneg_of_pos ht (div_pos hτ h₁)
  have h₃ := stable ha hb (Ioo_subset_Icc_self hx)
  have h₄ := solid_scaled hb (inv_pos.mpr h₁)
  have h₅ := inner_parameter hx ht hτ
  refine eq_support (solid_scaled (solid_mix h₃ h₄ t hτ) (inv_pos.mpr h₂))
    (stable ha hb h₅) ?_
  intro p
  rw [sup_scaled (solid_mix h₃ h₄ t hτ) (inv_pos.mpr h₂),
    layer_support h₃ h₄ ht hτ,direction ha hb hx,
    support ha hb h₅,support ha hb (Ioo_subset_Icc_self hx)]
  rw [inv_mul_eq_div,div_eq_iff h₂.ne']
  field_simp
  ring

theorem layer_difference (hA : PR.Solid A) (hB : PR.Solid B)
    (hx : x∈Ioo (0:ℝ) 1) (ha : 0≤a) (hab : a<b) (hτ : 0<τ)
    (hk : K=ON.segment A B x) (hd : D=(1-x)⁻¹ • B) (p : Dual n) :
    (supVal ((a+τ/(1-x))⁻¹ • (a • K+τ • D)) p -
     supVal ((b+τ/(1-x))⁻¹ • (b • K+τ • D)) p)/τ =
      (b-a)/((a+τ/(1-x))*(b+τ/(1-x))) * (supVal B p-supVal A p) := by
  have hb := ha.trans hab.le
  rw [layer_normalize hA hB hx ha hτ hk hd,layer_normalize hA hB hx hb hτ hk hd,
    support hA hB (inner_parameter hx ha hτ),support hA hB (inner_parameter hx hb hτ)]
  have h₁ := div_pos hτ (sub_pos.mpr hx.2)
  have h₂ := add_pos_of_nonneg_of_pos ha h₁
  have h₃ := add_pos_of_nonneg_of_pos hb h₁
  generalize τ/(1-x)=c at h₂ h₃ ⊢
  field_simp
  ring

end Planar.OU