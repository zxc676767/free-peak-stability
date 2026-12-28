import BBZSize
import BCWFan

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BCP
open Dimension HG BCW
variable {n : ℕ} {u : ℝ} {K P : Set (Space n)} {d : ℕ → ℝ}

theorem fan_solid (hp : PR.Solid P) : PR.Solid (fan P) := by
  have hc := fan_compact hp.compact hp.convex hp.nonempty
  exact ⟨hc,fan_convex P,hp.pos.trans_le (measureReal_mono (base P) hc.measure_lt_top.ne)⟩

/-- The inner perturbation contains a translate of the original body.
Both sets lie inside the perturbation by the hull of the origin and P. -/
theorem compare (hk : IsCompact K) (hp : PR.Solid P) (t : ℝ) :
    delta K (K+t • P) ≤ 2*delta K (K+t • fan P) := by
  have hc := hk.add (hp.compact.smul t)
  have hd := hk.add ((fan_solid hp).compact.smul t)
  have h₁ : K ⊆ K+t • fan P := fun y hy =>
    ⟨y,hy,0,⟨0,tip P,smul_zero _⟩,add_zero _⟩
  have h₂ : K+t • P ⊆ K+t • fan P := by
    rintro _ ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x,hx,_,Set.smul_mem_smul_set (base P hy),rfl⟩
  obtain ⟨p,hp'⟩ := hp.nonempty
  have h₃ : (fun x => t • p+x) '' K ⊆ K+t • P := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,_,Set.smul_mem_smul_set hp',add_comm _ _⟩
  have hv := measureReal_mono (μ:=volume) h₃ hc.measure_lt_top.ne
  rw [PR.vol_translate] at hv
  have hh := delta_triangle hk hd hc
  rw [delta_symm (K+t • fan P),NA.nested_delta hc hd h₂] at hh
  rw [NA.nested_delta hk hd h₁] at hh ⊢
  linarith only [hv,hh]

theorem size (hk : PR.Solid K) (hp : PR.Solid P)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0)) (hu : 0<u) :
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ j in atTop, delta (u • K) (u • K+d j • P) ≤ B*d j := by
  obtain ⟨B,hB,h⟩ := BBZ.size hk (fan_solid hp) (tip P) hd hd' hu
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [h] with j hj
  rw [mul_assoc]
  exact (compare (hk.compact.smul u) hp (d j)).trans (mul_le_mul_of_nonneg_left hj zero_le_two)

end Planar.BCP
