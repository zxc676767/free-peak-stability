import NIFace
import NISupport

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable [Finite ι]

theorem fit_of_stable (hk : IsCompact (cell L h)) (hp : ∀ i, L i p < h i)
    (hr : 0<r) (hstable : ∀ I, ∀ a∈Ioc (0:ℝ) r, reach L (h+a • w) I →
      reach L h I ∧ reach L (h+r • w) I) :
    Fits L h (w+r⁻¹ • h) := by
  let b := w+r⁻¹ • h
  intro t ht
  have hu : 0 < 1+t*r⁻¹ := by positivity
  have ht' : t/(1+t*r⁻¹) ∈ Ioc (0:ℝ) r := by
    refine ⟨div_pos ht hu, (div_le_iff₀ hu).mpr ?_⟩
    field_simp
    linarith
  change cell L (h+t • b)=cell L h + t • cell L b
  apply Subset.antisymm
  · refine by_faces (compact_any hk hp _) (hk.add ((compact_any hk hp b).smul _))
      ((convex L h).add ((convex L b).smul _)) ?_
    intro x hx
    let I := {i | L i x=(h+t • b) i}
    have hx' : reach L (h+t • b) I := ⟨x,hx,fun _ hi => hi⟩
    have he : (1+t*r⁻¹)⁻¹ • (h+t • b) = h+(t/(1+t*r⁻¹)) • w := by
      ext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,b]
      field_simp
      ring
    have he' := reach_scale hx' (inv_nonneg.mpr hu.le)
    rw [he] at he'
    obtain ⟨⟨y,hy,hy'⟩,hd⟩ := hstable I _ ht' he'
    have hf := reach_scale hd (inv_nonneg.mpr hr.le)
    rw [smul_add,inv_smul_smul₀ hr.ne',add_comm] at hf
    obtain ⟨z,hz,hz'⟩ := hf
    refine ⟨y+t • z,Set.add_mem_add hy (Set.smul_mem_smul_set hz),?_⟩
    intro i hi
    rw [map_add,map_smul,hy' i hi,hz' i hi]
    rfl
  rintro _ ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩
  exact add_mem hx hy ht.le

theorem lift_pos (hp : ∀ i, L i p < h i) (d : ι → ℝ) :
    ∃ a>(0:ℝ), ∀ i, 0<d i+a*(h i-L i p) := by
  have hu : ∀ᶠ a in atTop, ∀ i, 0<d i+a*(h i-L i p) := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [eventually_gt_atTop (-d i/(h i-L i p))] with t ht
    linarith only [(div_lt_iff₀ (sub_pos.mpr (hp i))).mp ht]
  exact ((eventually_gt_atTop 0).and hu).exists

/-- Every real list of facet shifts admits a strictly positive lift by
a dilation and a translation. Its whole two-parameter cone is exact. -/
theorem realize (hk : IsCompact (cell L h)) (hp : ∀ i, L i p < h i)
    (hh : ∀ i, 0≤h i) (d : ι → ℝ) :
    ∃ (w : ι → ℝ) (a : ℝ) (z : Space n), 0<a ∧
      (∀ i, w i=d i+a*h i+L i z) ∧ (∀ i, 0<w i) ∧
      IsCompact (cell L w) ∧ Fits L h w := by
  obtain ⟨a,ha,hd⟩ := lift_pos hp d
  let b : ι → ℝ := fun i => d i+a*(h i-L i p)
  have hx : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ I, ∀ u∈Ioc (0:ℝ) t,
      reach L (h+u • b) I → reach L h I ∧ reach L (h+t • b) I :=
    eventually_all.mpr (stable (compact_any hk hp (h+b)) fun i => (hd i).le)
  obtain ⟨r,hr,hs⟩ := (eventually_mem_nhdsWithin.and hx).exists
  change 0<r at hr
  refine ⟨b+r⁻¹ • h,a+r⁻¹,(-a) • p,by positivity,?_,?_,compact_any hk hp _,
    fit_of_stable hk hp hr hs⟩
  · intro i
    simp only [b,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_smul]
    ring
  intro i
  exact add_pos_of_pos_of_nonneg (hd i) (mul_nonneg (inv_nonneg.mpr hr.le) (hh i))

end Planar.NI
