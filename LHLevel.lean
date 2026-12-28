import LHCoordinates

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}
variable {ι : Type*} {L : Filter ι} {F : ι → Space 2 → ℝ} {Z : ι → Space 2}
variable {D G : ι → Set (Space 2)}
variable {m : ι → Map₂}

def Dlevel (s u v : ℝ) (F : ι → Space 2 → ℝ) (Z : ι → Space 2) (m : ι → Map₂)
    (y : ℝ) (i : ι) := m i '' H s u v (F i) (Z i) y

theorem level_data (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hF : Tendsto F L (near 2 s)) (Z : ι → Space 2)
    (hm : ∀ᶠ i in L, MeasurePreserving (m i) volume volume) :
    ∀ᶠ i in L,
      (∀ y>0, PR.Solid (H s u v (F i) (Z i) y)) ∧
      PR.Solid (Dlevel s u v F Z m v i) ∧ volume.real (Dlevel s u v F Z m v i)=1 := by
  filter_upwards [hm,hF.eventually (near_data 2 s),
    hF.eventually (near_cross (by decide) hs h)] with i hi hf hk
  have he (y) (hy : 0<y) : PR.Solid (H s u v (F i) (Z i) y) :=
    HG.body_solid hf.1 (scale_pos hf.1 hk.1) hk.2.1 _ (MT.T_mem s hy)
  have hv := solid_image hi (he v (h.lo.trans h.hi))
  refine ⟨he,hv,?_⟩
  have hh := vol_pull hi hv.compact
  rw [preimage_image_eq _ (m i).injective] at hh
  exact hh.symm.trans (H_unit hf.1 (by decide) h.lo h.hi hk.1 _).2

theorem limit_volume [L.NeBot] (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hF : Tendsto F L (near 2 s)) (hm : ∀ᶠ i in L, MeasurePreserving (m i) volume volume)
    (hK : Body K)
    (he : Tendsto (fun i => Metric.hausdorffDist K (Dlevel s u v F Z m v i)) L (𝓝 0)) :
    volume.real K=1 := by
  have hl := level_data hs h hF Z hm
  have ht := volume_limit hK (hl.mono fun _ hi => body hi.2.1) he
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hl.mono fun _ hi => hi.2.2.symm))

def Eval (s u v : ℝ) (F : ι → Space 2 → ℝ) (Z : ι → Space 2) (m : ι → Map₂)
    (D : ι → Set (Space 2)) (i : ι) :=
  deviation (Dlevel s u v F Z m u i) (Dlevel s u v F Z m v i) (D i) /
    (Real.sqrt (V.errorV s (F i))*span s u v (F i))

theorem eval_pull (h : Roots 2 s u v) (i : ι)
    (hi : MeasurePreserving (m i) volume volume) (hD : Body (D i))
    (hl : ∀ y>0, PR.Solid (H s u v (F i) (Z i) y)) :
    Eval s u v F Z m D i = score s u v (F i) (Z i) (m i ⁻¹' D i) := by
  rw [Eval,score,deviation,deviation,mixed_pull hi (hl _ h.lo).compact hD.compact,
    mixed_pull hi (hl _ (h.lo.trans h.hi)).compact hD.compact]
  rfl

end Planar.LH
