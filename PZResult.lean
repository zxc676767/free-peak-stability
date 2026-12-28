import PZEquality
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PZ
open PK JD Dimension NP NJ LD LY JS LU JGTV ND Ref LK LP NA OD PI
variable {K : Profile₂} {s u v r l y : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x ξ : Space 2} {b V : Dual 2 → Space 2 → ℝ}
  {hk : PR.Solid X} {hz : z∈interior X}
variable {l₀ : JD.Test Z} {B L : ℝ → ℝ} {a c : ℝ}
variable {A C : Set (Dual 2)} {p : Dual 2}

variable {ε : ℕ → ℝ}
theorem equality (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L) (hp : LX.Peak B L c)
    (hr : Roots 2 s u v)
    (hf : ∀ j, Law s (F j)) (he : ∀ j, 0<ε j) (ht : Tendsto ε atTop (𝓝 0))
    (hb : ∀ j, Planar.V.errorV s (F j) ≤ ε j) :
    let A := fun j => level (F j) u
    let D := fun j => level (F j) v
    Tendsto (fun j => FP.dist s (F j)/FP.modulus 2 s (ε j)) atTop (𝓝 1) ↔
      Tendsto (fun j => Planar.V.errorV s (F j)/ε j) atTop (𝓝 1) ∧
      Tendsto (fun j => NC.slack s u v (F j)/ε j) atTop (𝓝 0) ∧
      Tendsto (fun j => NL.objective s u v (A j) (D j) /
        Real.sqrt (NL.energy s u v (A j) (D j))) atTop (𝓝 (OK.sharp s B L c)) :=
  PW.equality hs hq hp (sequential hs hr hq hp) hr hf he ht hb

theorem trapezoid_iff (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L) (hp : LX.Peak B L c)
    {U Γ : ℕ → ℝ} {W : ℕ → Space 2}
    (hf : ∀ᶠ i in atTop, 1≤U i ∧ 0≤Γ i ∧ OK.Placed s (U i) (Γ i) (W i) (F i))
    (hε : Tendsto ε atTop (𝓝[>] 0)) (hb : ∀ᶠ i in atTop, Planar.V.errorV s (F i)≤ε i) :
    Tendsto (fun j => FP.dist s (F j)/FP.modulus 2 s (ε j)) atTop (𝓝 1) ↔
      Tendsto (fun j => Planar.V.errorV s (F j)/ε j) atTop (𝓝 1) ∧
      Tendsto U atTop (𝓝ˢ (Icc (B c/B (-c)) (L (-c)/B c))) ∧
      Tendsto (fun j => W j 0/Real.sqrt (Planar.V.errorV s (F j))) atTop (𝓝 0) := by
  obtain ⟨u,v,h⟩ := roots_exist (by decide) hs
  exact PW.trapezoid_iff hs hq hp (sequential hs h hq hp) hf hε hb

theorem extremal_limit (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hq : LB.QData s B L) (ha : LX.Peak B L a) (hun : ∀ t, LX.Peak B L t → t=a)
    (hf : Tendsto F atTop (near 2 s))
    (he : Tendsto (fun j => FP.dist s (F j)/rate s F j) atTop (𝓝 (OK.sharp s B L a))) :
    ∃ (k : ℕ → ℕ) (m : ℕ → planeMap) (o w : ℕ → Space 2) (X : Set (Space 2))
      (U : Dual 2 → ℝ), StrictMono k ∧ OC.Limit s u v (F ∘ k) m o w X U ∧
      FlatMid s u v (F ∘ k) m o ∧
      ∃ (hk : PR.Solid X) (z : Space 2) (hz : z∈interior X),
        ∃ x∈(prof hk hz).body, Tendsto (foot s u v (F ∘ k) o w z) atTop (𝓝 x) ∧
          ∃ l₀ : JD.Test PI.Z, PK.Polar s (prof hk hz) x l₀ ∧
            Certificate s u v (prof hk hz) X x U B L a l₀ := by
  obtain ⟨k,m,o,w,X,U,hk,hl,hm,hK,z,hz,x,hx,ht⟩ := flat_extract hs h hf
  exact ⟨k,m,o,w,X,U,hk,hl,hm,hK,z,hz,x,hx,ht,
    saturated hs h hl hK hz hx hq ha hun ht hm (he.comp hk.tendsto_atTop)⟩
end Planar.PZ
