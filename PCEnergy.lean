import PCFinite
import NNInvariant
import OUAll
import OQMoving
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}
variable {X Y Z W : Set (Space (m+2))}
  {F : ℝ → Space (m+2) → ℝ} {P : ι → Dual (m+2)}
  {u₀ : Space (m+2)} {x : ℝ}

open NI ON

theorem endpoint_height (H : Fan A B L h w) (ht : t∈Ioo (0:ℝ) 1) (i : ι) :
    supVal B (L i)=w i := by
  obtain ⟨p,hp,hq⟩ := H.face t ht i
  have hh : p∈cell L (offset h w t) := by
    intro j
    by_cases h : j=i
    · subst j; exact hp.le
    exact (hq j h).le
  rw [H.path (Ioo_subset_Icc_self ht)] at hh
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩ := hh
  obtain ⟨b',hb',he,_⟩ := sup_bound H.right (L i)
  have hm := sup_mem H.right hb (L i)
  rw [←H.endpoints.1] at ha
  rw [←H.endpoints.2] at hb'
  simp only [map_add,map_smul,smul_eq_mul,offset,Pi.add_apply,Pi.smul_apply] at hp
  apply le_antisymm (he.trans_le (hb' i))
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [hp,mul_le_mul_of_nonneg_left (ha i) (sub_nonneg.mpr ht.2.le),
    mul_le_mul_of_nonneg_left hm ht.1.le]

theorem energy_independent (G : Data X Y) (hx : x∈Ioo (0:ℝ) 1)
    (hk : Z=segment X Y x) (hd : W=(1-x)⁻¹ • Y) (hz : 0∈Z)
    (hQ : 0<OQ.Q Z X Y) :
    Independent G.D (offset G.h G.w x) (fun i => supVal W (G.D i)) := by
  rintro ⟨a,z,he⟩
  have ht := Ioo_subset_Icc_self hx
  have hh : ∀ i, 0≤offset G.h G.w x i := by
    rw [hk,←G.H.path ht] at hz
    intro i
    simpa only [map_zero] using hz i
  obtain ⟨p,hp⟩ := G.H.strict ht
  have hu : ∀ i, (G.w-G.h) i=(a-(1-x)⁻¹)*offset G.h G.w x i+G.D i z := by
    intro i
    have h := he i
    dsimp only at h
    have h₁ := sub_pos.mpr hx.2
    rw [hd,OQ.sup_scaled G.H.right (inv_pos.mpr h₁),endpoint_height G.H hx] at h
    rw [sub_mul,sub_add_eq_add_sub,←h]
    simp only [Pi.sub_apply,offset,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  have h₀ := (NN.trivial_energy (G.H.solid ht) hp (G.H.face x hx) hh G.F hu).2
  have hD : OQ.Diff X Y X Y 1 := fun _ => (one_mul _).symm
  rw [hk,OQ.identify G.H.left G.H.right G.H.left G.H.right hD zero_lt_one hx,
    ←OQ.data_energy G 1 hx,Data.energy,inv_one,one_smul,h₀] at hQ
  exact lt_irrefl _ hQ

end Planar.PC