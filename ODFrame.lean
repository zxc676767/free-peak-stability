import ODLocal
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

open JS LU JGTV ND Ref LK LP NA
variable {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}

variable {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}


def FlatMid (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (m : ℕ → planeMap) (o : ℕ → Space 2) :=
  Tendsto (fun j => (volume.real (middle F m o u v j)-1)/rate s F j) atTop (𝓝 0)

theorem flat_extract (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) :
    ∃ (k : ℕ → ℕ) (m : ℕ → planeMap) (o w : ℕ → Space 2) (X₀ : Set (Space 2))
      (U : Dual 2 → ℝ), StrictMono k ∧ OC.Limit s u v (F ∘ k) m o w X₀ U ∧
      FlatMid s u v (F ∘ k) m o ∧
      ∃ (hk : PR.Solid X₀) (z : Space 2) (hz : z∈interior X₀),
        ∃ x∈(prof hk hz).body, Tendsto (foot s u v (F ∘ k) o w z) atTop (𝓝 x) := by
  obtain ⟨R,D,N,e,z,_,_,hg,w',q,V₀,K',U',hq,hK,_,hv,hd,hu,ht,_,_⟩ :=
    OA.planar hs h hf
  let k (i) := q i+N
  have hk : StrictMono k := fun _ _ h => Nat.add_lt_add_right (hq h) _
  have hl : OC.Limit s u v (F ∘ k) (e ∘ q) (z ∘ q) (w' ∘ q) K' U' :=
    ⟨hf.comp hk.tendsto_atTop,fun i => (hg (q i)).1,fun i => (hg (q i)).2.1,
      fun i => (hg (q i)).2.2.1,fun i => Real.sqrt_pos.mpr (hg (q i)).2.2.2.2.2.2.2.1,
      hK,hv,hd,hu,ht⟩
  obtain ⟨a,ha⟩ := hK.interior_nonempty
  obtain ⟨l,hl',hm,x,hx,hy⟩ := select hs h hl hK ha
  refine ⟨k ∘ l,_,_,_,K',U',hk.comp hl',hm,?_,hK,a,ha,x,hx,hy⟩
  have h₀ := ((error_limit 2 s).comp hl.1).sqrt
  rw [Real.sqrt_zero] at h₀
  have h₁ := h₀.const_mul D
  rw [mul_zero] at h₁
  suffices hh : FlatMid s u v (F ∘ k) (e ∘ q) (z ∘ q) from hh.comp hl'.tendsto_atTop
  refine squeeze_zero ?_ ?_ h₁
  · intro i
    obtain ⟨_,ha,hb,ha',hb',_,_,_,_⟩ := hg (q i)
    simp only [middle,Function.comp_apply,k]
    exact div_nonneg (by linarith only [OA.mid ha' hb',KL.Plane.mixed_ge ha hb ha' hb'])
      (Real.sqrt_nonneg _)
  intro i
  obtain ⟨_,_,_,_,_,_,_,hp,hb⟩ := hg (q i)
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr
  rw [mul_assoc]
  rw [sq] at hb
  exact hb

end Planar.OD
