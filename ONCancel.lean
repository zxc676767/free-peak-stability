import NIResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

theorem solid_add (ha : PR.Solid A) (hb : PR.Solid B) : PR.Solid (A+B) := by
  have hc := ha.compact.add hb.compact
  refine ⟨hc,ha.convex.add hb.convex,?_⟩
  obtain ⟨x,hx⟩ := ha.nonempty
  have hu : (fun y => x+y) '' B ⊆ A+B := by
    rintro _ ⟨y,hy,rfl⟩
    exact Set.add_mem_add hx hy
  exact hb.pos.trans_le ((PR.vol_translate B x).symm.trans_le
    (measureReal_mono hu hc.measure_lt_top.ne))

theorem solid_mix (ha : PR.Solid A) (hb : PR.Solid B) (t : ℝ) (hu : 0<u) : PR.Solid (t • A+u • B) := by
  have hc := (ha.compact.smul t).add (hb.compact.smul u)
  refine ⟨hc,(ha.convex.smul _).add (hb.convex.smul _),?_⟩
  obtain ⟨x,hx⟩ := ha.nonempty
  have hv : (fun y => t • x+y) '' (u • B) ⊆ t • A+u • B := by
    rintro _ ⟨y,hy,rfl⟩
    exact Set.add_mem_add (Set.smul_mem_smul_set hx) hy
  have hp : 0<volume.real (u • B) := by rw [smul_volume _ hu.le];exact mul_pos (pow_pos hu _) hb.pos
  exact hp.trans_le ((PR.vol_translate _ _).symm.trans_le (measureReal_mono hv hc.measure_lt_top.ne))

/-- Minkowski cancellation via strict separation. The endpoints need
not have the same face lattice. -/
theorem cancel (ha : PR.Solid A) (hb : PR.Solid B)
    (he : A+B=cell L (h+w)) (hm : A⊆cell L h) (hk : B⊆cell L w)
    (hu : 0≤u) (hv : 0≤v) (hr : 0<u+v) :
    cell L (u • h+v • w)=u • A+v • B := by
  ext x
  constructor
  · intro hx
    by_contra hz
    have hc := (ha.compact.smul u).add (hb.compact.smul v)
    obtain ⟨f,s,hf,hg⟩ := geometric_hahn_banach_point_closed
      ((ha.convex.smul u).add (hb.convex.smul v)) hc.isClosed hz
    obtain ⟨a,ha',ha''⟩ := ha.compact.exists_isMinOn ha.nonempty f.continuous.continuousOn
    obtain ⟨b,hb',hb''⟩ := hb.compact.exists_isMinOn hb.nonempty f.continuous.continuousOn
    have ho : x+v • a+u • b ∈ (u+v) • (A+B) := by
      rw [he,←cell_smul _ _ hr]
      intro i
      have hi := hx i
      simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
      linarith only [hi,mul_le_mul_of_nonneg_left (hm ha' i) hv,
        mul_le_mul_of_nonneg_left (hk hb' i) hu]
    obtain ⟨_,⟨c,hc',d,hd',rfl⟩,heq⟩ := ho
    have h₁ := hf.trans (hg (u • a+v • b)
      (Set.add_mem_add (Set.smul_mem_smul_set ha') (Set.smul_mem_smul_set hb')))
    have h₂ := congrArg f heq
    dsimp only at h₂
    simp only [map_add,map_smul,smul_eq_mul] at h₁ h₂
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (ha'' hc') hr.le,
      mul_le_mul_of_nonneg_left (hb'' hd') hr.le]
  rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩ i
  dsimp only
  rw [map_add,map_smul,map_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hm hx i) hu) (mul_le_mul_of_nonneg_left (hk hy i) hv)

end Planar.ON
