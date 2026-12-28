import ODResult

noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PA
open Dimension NP NJ KY LD LY OD
open JS LU JGTV ND Ref LK LP NA
variable {K : Profile₂} {G : ℕ → Profile₂}
  {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}
  {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}
  {A B : Set (Space 2)} {ε δ q C : ℝ}


/-- Two-sided inclusion, with the inner inclusion required only at a positive scale. -/
def Band (K : Profile₂) (ε : ℝ) (A : Set (Space 2)) : Prop :=
  A ⊆ (1+ε) • K.body ∧ (ε < 1 → (1-ε) • K.body ⊆ A)

theorem band_empty (he : 1 ≤ ε) : Band K ε ∅ :=
  ⟨empty_subset _,fun ht => (not_lt_of_ge he ht).elim⟩

theorem band_slice {a : Dual 2 → ℝ} (he : 0 ≤ ε)
    (ha : ∀ p, ∀ r : ℝ, 0 < r → a (r • p) = r * a p)
    (hb : ∀ p ∈ bodyPolar K.body, |δ*a p| ≤ ε) :
    Band K ε (OD.slice K δ a) := by
  have hh (p : Dual 2) : |δ*a p| ≤ ε*supVal K.body p := by
    by_cases h : p=0
    · subst p
      have ht := ha 0 2 (by norm_num)
      rw [smul_zero] at ht
      obtain ⟨x,_,hx,_⟩ := sup_bound (solid K) 0
      simp [hx,show a 0=0 by linarith only [ht]]
    obtain ⟨r,hr,hp,hq⟩ := OD.normalized K h
    have hm := hb _ hp
    rw [ha _ _ hr,mul_left_comm,abs_mul,abs_of_pos hr] at hm
    rw [OC.sup_smul (solid K) _ hr] at hq
    apply le_of_mul_le_mul_left _ hr
    rwa [mul_left_comm r ε,hq,mul_one]
  constructor
  · intro x hx
    have ht : 0 < 1+ε := by positivity
    have hi : (1+ε)⁻¹ • x ∈ K.body := by
      by_contra hn
      obtain ⟨p,b,hp,hb'⟩ := geometric_hahn_banach_closed_point K.hc K.hk.isClosed hn
      obtain ⟨w,hw,he',_⟩ := sup_bound (solid K) p
      have hm : p ((1+ε)⁻¹ • x) ≤ supVal K.body p := by
        rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ ht]
        linarith only [hx p,(abs_le.mp (hh p)).2]
      exact not_lt.mpr (hm.trans_eq he') ((hp w hw).trans hb')
    exact ⟨_,hi,smul_inv_smul₀ ht.ne' x⟩
  rintro ht _ ⟨w,hw,rfl⟩ p
  rw [map_smul,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (sup_mem (solid K) hw p)
    (sub_nonneg.mpr ht.le)).trans (by linarith only [(abs_le.mp (hh p)).1])

theorem undo_area (he : MeasurePreserving e volume volume)
    (o b z : Space 2) (hp : 0 < factor s u v f₀ y)
    (K : Profile₂) {t : ℝ} (ht : 0 ≤ t) :
    let X := undo s u v f₀ e o b z y (t • K.body)
    IsCompact X ∧ volume.real X = (factor s u v f₀ y)^2 * t^2 * volume.real K.body := by
  intro X
  let W := z+(2*weight s u v (offsetF s u v f₀) y-1) • b
  let D := move (o-W) (t • K.body)
  have hc : IsCompact D := (K.hk.smul t).image (continuous_id.sub continuous_const)
  have h₀ : X = factor s u v f₀ y • (e ⁻¹' D) := by
    have h₁ : e ⁻¹' D=e.symm '' D := by
      ext x
      constructor
      · exact fun h => ⟨e x,h,e.symm_apply_apply x⟩
      rintro ⟨w,hw,rfl⟩
      simpa using hw
    rw [h₁]
    change X=(fun w => factor s u v f₀ y • w) '' (e.symm '' D)
    simp only [X,undo,D,move,image_image,W,sub_sub_eq_add_sub]
  have h₁ {D : Set (Space 2)} {a : ℝ} (ha : 0 ≤ a) :
      volume.real (a • D) = a^2 * volume.real D := by
    simpa only [BL.shell,zero_add] using BL.shell_vol D 0 ha
  constructor
  · exact (K.hk.smul t).image (by fun_prop)
  rw [h₀,h₁ hp.le,LH.vol_pull he hc,show D=move (o-W) (t • K.body) from rfl,
    move_vol,h₁ ht,mul_assoc]

private theorem delta_le {D E : Set (Space 2)} (hD : IsCompact D) (hE : IsCompact E)
    (ha : A ⊆ D) (hb : B ⊆ D) (ha' : E ⊆ A) (hb' : E ⊆ B) :
    HG.delta A B ≤ 2 * (volume.real D - volume.real E) := by
  have ht : volume (D \ E) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono diff_subset) hD.measure_lt_top).ne
  rw [← measureReal_diff (ha'.trans ha) hE.measurableSet hD.measure_lt_top.ne, two_mul]
  exact add_le_add (measureReal_mono (diff_subset_diff ha hb') ht)
    (measureReal_mono (diff_subset_diff hb ha') ht)

theorem band_area (he : MeasurePreserving e volume volume)
    (o b z : Space 2) (hp : 0 < factor s u v f₀ y)
    (hε : 0 ≤ ε) (ha : Band K ε A) (hb : Band K ε B) :
    HG.delta (undo s u v f₀ e o b z y A) (undo s u v f₀ e o b z y B) ≤
      8 * (factor s u v f₀ y)^2 * ε * (1+ε) * volume.real K.body := by
  have hm {D H : Set (Space 2)} (hd : D ⊆ H) :
      undo s u v f₀ e o b z y D ⊆ undo s u v f₀ e o b z y H := Set.image_mono hd
  obtain ⟨hd,h₁⟩ := undo_area he o b z hp K (show 0 ≤ 1+ε by positivity)
  have hv := (solid K).pos
  by_cases ht : ε < 1
  · obtain ⟨hc,h₂⟩ := undo_area he o b z hp K (sub_nonneg.mpr ht.le)
    refine (delta_le hd hc (hm ha.1) (hm hb.1) (hm (ha.2 ht)) (hm (hb.2 ht))).trans ?_
    rw [h₁,h₂]
    have hh : 0 ≤ 8 * (factor s u v f₀ y)^2 * ε^2 * volume.real K.body := by positivity
    linarith only [hh]
  refine (delta_le hd isCompact_empty (hm ha.1) (hm hb.1) (empty_subset _) (empty_subset _)).trans ?_
  rw [h₁,measureReal_empty,sub_zero]
  have hh : 1+ε ≤ 4*ε := by linarith only [ht]
  have hq := mul_le_mul_of_nonneg_left hh (show
    0 ≤ 2 * (factor s u v f₀ y)^2 * (1+ε) * volume.real K.body by positivity)
  linarith only [hq]

end Planar.PA
