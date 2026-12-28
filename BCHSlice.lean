import BAPWindow
import PRModel
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BCH
open Dimension BAP
variable {n : ℕ} {e : NI.Chart n} {z a b c t : ℝ}
  {A : Set (Space (n+1))} {F G : Set (Space n)} {p : Space n}


def below (e : NI.Chart n) (A : Set (Space (n+1))) (b : ℝ) :=
  A ∩ {x | (e x).1 ≤ b}

def mass (e : NI.Chart n) (A : Set (Space (n+1))) (b : ℝ) :=
  volume.real (below e A b)

theorem compact_below (hA : IsCompact A) (e : NI.Chart n) (b : ℝ) :
    IsCompact (below e A b) :=
  hA.inter_right (isClosed_le e.continuous.fst continuous_const)

theorem below_mono (e : NI.Chart n) (A : Set (Space (n+1))) (hcb : c≤b) :
    below e A c ⊆ below e A b :=
  fun _ hx => ⟨hx.1,(show _≤c from hx.2).trans hcb⟩

def slab (e : NI.Chart n) (A : Set (Space (n+1))) (c b : ℝ) :=
  (e '' below e A b) \ (e '' below e A c)

theorem slab_mass (he : Jacobian e z) (hA : IsCompact A) (hcb : c≤b) :
    volume.real (slab e A c b)=z*(mass e A b-mass e A c) := by
  have hb := compact_below hA e b
  have hc := compact_below hA e c
  rw [slab,measureReal_diff (image_mono (below_mono e A hcb))
    (hc.image e.continuous).measurableSet (hb.image e.continuous).measure_lt_top.ne,
    he _ hb,he _ hc,mul_sub]
  rfl

theorem slab_upper (e : NI.Chart n) (hG : ∀ x∈A, (e x).2∈G) (c b : ℝ) :
    slab e A c b ⊆ Ioc c b ×ˢ G := by
  rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
  exact ⟨⟨lt_of_not_ge (fun h => hy ⟨x,⟨hx.1,h⟩,rfl⟩),hx.2⟩,hG x hx.1⟩

theorem slab_lower (hF : ∀ v∈Ioc c b, ∀ u∈F, e.symm (v,u)∈A) :
    Ioc c b ×ˢ F ⊆ slab e A c b := by
  rintro ⟨v,u⟩ ⟨hv,hu⟩
  refine ⟨⟨e.symm (v,u),⟨hF v hv u hu,?_⟩,e.apply_symm_apply _⟩,?_⟩
  · change (e (e.symm (v,u))).1 ≤ b
    rw [e.apply_symm_apply]
    exact hv.2
  rintro ⟨x,hx,h⟩
  have hh : (e x).1≤c := hx.2
  rw [h] at hh
  exact not_le_of_gt hv.1 hh

theorem prism_mass (F : Set (Space n)) (hcb : c≤b) :
    volume.real (Ioc c b ×ˢ F)=(b-c)*volume.real F := by
  rw [Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hcb)]

theorem increments (he : Jacobian e z) (hA : IsCompact A) (hG : IsCompact G)
    (hu : ∀ x∈A, (e x).2∈G) (hcb : c≤b)
    (hl : ∀ v∈Ioc c b, ∀ u∈F, e.symm (v,u)∈A) :
    (b-c)*volume.real F ≤ z*(mass e A b-mass e A c) ∧
      z*(mass e A b-mass e A c) ≤ (b-c)*volume.real G := by
  have hfin : volume (Ioc c b ×ˢ G) ≠ ⊤ :=
    measure_ne_top_of_subset
      (show Ioc c b ×ˢ G ⊆ Icc c b ×ˢ G from fun _ h => ⟨Ioc_subset_Icc_self h.1,h.2⟩)
      (isCompact_Icc.prod hG).measure_lt_top.ne
  have hs := slab_upper e hu c b
  rw [←slab_mass he hA hcb,←prism_mass F hcb,←prism_mass G hcb]
  exact ⟨measureReal_mono (slab_lower hl) (measure_ne_top_of_subset hs hfin),
    measureReal_mono hs hfin⟩

end Planar.BCH
