import BAPGeometry
import BAPLine
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension ND NP NJ OQ OP LU JGTV LK LT JS Ref
open OW YR
variable {n : ℕ} {K : Set (Space n)} {S H J Y : ℕ → Set (Space n)}
  {d a : ℕ → ℝ} {α : ℝ} {F G : Dir n → ℝ} {U V : ℕ → Dir n → ℝ}

variable {A B C : Set (Space n)}

theorem inner_rays (ha : PR.Solid A) (hb : PR.Solid B) (hc : PR.Solid C)
    (ha₀ : 0∈interior A) (hb₀ : 0∈interior B)
    (ht : α∈Icc (0:ℝ) 1) (hi : ON.segment A B α ⊆ C) :
    0∈interior C ∧ ∀ ω, rayLine A B α ω^n ≤ power C ω := by
  have hc₀ : 0∈interior C := by
    have hs : A∩B ⊆ C := by
      intro x hx
      apply hi
      exact ⟨_,⟨x,hx.1,rfl⟩,_,⟨x,hx.2,rfl⟩,
        by change (1-α) • x+α • x=x;rw [←add_smul,sub_add_cancel,one_smul]⟩
    exact interior_mono hs (by rw [interior_inter]; exact ⟨ha₀,hb₀⟩)
  refine ⟨hc₀,?_⟩
  intro w
  obtain ⟨hx,hx'⟩ := ray ha ha₀ (dir_nz w)
  obtain ⟨hy,hy'⟩ := ray hb hb₀ (dir_nz w)
  have hd : 0≤rayLine A B α w := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.le)
    (mul_nonneg ht.1 hy.le)
  have hm : rayLine A B α w • w.1 ∈ C := by
    apply hi
    unfold rayLine
    rw [add_smul,mul_smul,mul_smul]
    exact Set.add_mem_add (Set.smul_mem_smul_set hx') (Set.smul_mem_smul_set hy')
  have hg := gauge_le_one_of_mem hm
  rw [gauge_smul_of_nonneg hd,smul_eq_mul] at hg
  apply pow_le_pow_left₀ hd
  rw [reach,←one_div]
  exact (le_div_iff₀ (gauge_good hc hc₀ (dir_nz w))).mpr hg

theorem Beyond.rays (h : Beyond A B C α) (ha : PR.Solid A) (hb : PR.Solid B)
    (hc : PR.Solid C) (ha₀ : 0∈interior A) (hb₀ : 0∈interior B)
    (hc₀ : 0∈interior C) (w : Dir n) : power C w ≤ rayLine A B α w^n := by
  have hx := zero_lt_one.trans h.1
  have hi : ON.segment A ((1:ℝ) • C) α⁻¹ ⊆ B := by rw [one_smul]; exact h.2
  have hg := OT.radial_gap_nonneg ha hb hc ha₀ hb₀ hc₀ (inv_pos.mpr hx)
    (inv_lt_one_of_one_lt₀ h.1).le zero_le_one hi w
  rw [OW.gap,div_inv_eq_mul,one_mul] at hg
  apply pow_le_pow_left₀ (ray hc hc₀ (dir_nz w)).1.le
  change OT.radial C w ≤ (1-α)*OT.radial A w+α*OT.radial B w
  linarith only [hg]

theorem beyond_center [Nontrivial (Space n)] (h : Aligned K S H J d F)
    (ha : Tendsto a atTop (𝓝 α))
    (hy : ∀ᶠ j in atTop, PR.Solid (Y j)) (hv : Tendsto (fun j => volume.real (Y j)) atTop (𝓝 1))
    (hb : ∀ᶠ j in atTop, Beyond (S j) (H j) (Y j) (a j)) :
    ∀ᶠ j in atTop, 0∈interior (Y j) := by
  let W := fun j => if PR.Solid (Y j) then Y j else K
  have hw (j) : PR.Solid (W j) := by
    unfold W; split
    · assumption
    exact h.body
  have hY : ∀ᶠ j in atTop, W j=Y j := hy.mono fun j hj => if_pos hj
  have hW : Tendsto (fun j => volume.real (W j)) atTop (𝓝 1) :=
    hv.congr' (hY.mono fun _ hj => congrArg _ hj.symm)
  have hx : 0<α := zero_lt_one.trans_le
    (ge_of_tendsto ha (hb.mono fun _ hj => hj.1.le))
  have hi : ∀ᶠ j in atTop, ON.segment (S j) ((1:ℝ) • W j) (a j)⁻¹ ⊆ H j := by
    filter_upwards [hY,hb] with j hj hb'
    rw [one_smul,hj]
    exact hb'.2
  have ht := OV.near_end h.body h.center h.unit h.left h.right hw h.nearA h.nearB hW
    (inv_pos.mpr hx) (ha.inv₀ hx.ne') (β:=fun _ => 1) tendsto_const_nhds hi
  filter_upwards [MD.inside h.body.compact h.body.nonempty hw ht isCompact_singleton
    (singleton_subset_iff.mpr h.center),hY] with j hj he
  rw [←he]
  exact hj (mem_singleton 0)

end Planar.BAP
