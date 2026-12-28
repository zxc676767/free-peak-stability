import XYShape
import XWSingle
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XW
open Dimension JS NP NJ ND Ref OD PI PZ XY
variable {s u v a q : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → LH.Map₂} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x : Space 2} {B L : ℝ → ℝ}
  {A : Set KG.E} {S : KG.Profile A}

/-- The peak is unique for any representatives of the quantile prices. -/
theorem unique (hs : 0<1+2*s) (hq : LB.QData s B L) (ha : LX.Peak B L a) :
    ∀ t, LX.Peak B L t → t=a := by
  letI := LB.ν_prob hs
  letI := LB.unit_prob
  obtain ⟨⟨_,hf⟩,⟨_,hl⟩⟩ := hq
  exact fun _ ht => (FG.quantile_maximizer hf hl).unique ht ha

theorem binding (hs : 0<1+2*s) (hq : LB.QData s B L) (ha : LX.Peak B L a) :
    B a^2=L (-a)*B (-a) := (crossing hs hq ha).trans (mul_comm _ _)

/-- Every extremal limit is an affine trapezoid, with the distinguished
point on the shorter edge and a single prescribed ratio of the lengths. -/
theorem shape_of_saturation (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (hx : x∈(prof hk hz).body) (hq : LB.QData s B L) (ha : LX.Peak B L a)
    (ht : Tendsto (foot s u v F o w z) atTop (𝓝 x)) (hm : FlatMid s u v F m o)
    (he : Tendsto (fun j => FP.dist s (F j)/rate s F j) atTop (𝓝 (OK.sharp s B L a))) :
    Trapezium X (z+x) (B a/B (-a)) := by
  have hs' : 0<1+2*s := by simpa using hs
  exact XY.rigid_of_saturation hs h hl hk hz hx hq ha (unique hs' hq ha) ht hm he
    (binding hs' hq ha)

/-- No limit body or coordinate system needs to be supplied in advance. -/
theorem extremal_limit (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hq : LB.QData s B L) (ha : LX.Peak B L a)
    (hf : Tendsto F atTop (near 2 s))
    (he : Tendsto (fun j => FP.dist s (F j)/rate s F j) atTop (𝓝 (OK.sharp s B L a))) :
    ∃ (k : ℕ → ℕ) (m : ℕ → LH.Map₂) (o w : ℕ → Space 2) (X : Set (Space 2))
      (U : Dual 2 → ℝ), StrictMono k ∧ OC.Limit s u v (F ∘ k) m o w X U ∧
      FlatMid s u v (F ∘ k) m o ∧
      ∃ (hk : PR.Solid X) (z : Space 2) (hz : z∈interior X),
        ∃ x∈(prof hk hz).body, Tendsto (foot s u v (F ∘ k) o w z) atTop (𝓝 x) ∧
          Trapezium X (z+x) (B a/B (-a)) := by
  obtain ⟨k,m,o,w,X,U,hk,hl,hm,hK,z,hz,x,hx,ht⟩ := flat_extract hs h hf
  exact ⟨k,m,o,w,X,U,hk,hl,hm,hK,z,hz,x,hx,ht,
    shape_of_saturation hs h hl hK hz hx hq ha ht hm (he.comp hk.tendsto_atTop)⟩

/-- Exact saturation criterion for the signed dual observation. -/
theorem two_normals_iff (hs : 0<1+((2:ℕ):ℝ)*s) (hr : Roots 2 s u v)
    (ht : OC.Limit s u v F m o w X U) (hx : x∈X)
    (hq : LB.QData s B L) (ha : LX.Peak B L a)
    (hd : |q|=1) :
    PX.Saturated s u v X x U B L a q ↔
      ∃ (e : KG.E ≃L[ℝ] Space 2) (S : KG.Profile (e ⁻¹' X)),
        MeasurePreserving e volume volume ∧ (∀ z, ‖e z‖^2 = z.1^2+z.2^2) ∧
        Rigid S (e.symm x).1 (B a/B (-a)) ∧
        2*q*(U (OC.form e (1,0))+U (OC.form e (-1,0))) = OC.width s u v*S.width := by
  have hs' : 0<1+2*s := by simpa using hs
  exact XY.saturation_iff hs hr ht hx hq ha (unique hs' hq ha) hd (binding hs' hq ha)

theorem eligible_iff (hs : 0<1+2*s) (hq : LB.QData s B L) (ha : LX.Peak B L a) :
    XS.Eligible S B L a ↔ volume.real A=1 ∧ S.left=0 ∧ 0∈A ∧ PX.trapezoid S ∧
      0<PX.size S 0 ∧ PX.size S 1/PX.size S 0=B a/B (-a) :=
  XY.eligible_iff hs hq ha (binding hs hq ha)

/-- Every such unit profile with the marked point at the origin gives
an extremizing family of genuine densities. -/
theorem attain (hs : 0<1+2*s) (hq : LB.QData s B L) (ha : LX.Peak B L a)
    (h : volume.real A=1 ∧ S.left=0 ∧ 0∈A ∧ PX.trapezoid S ∧
      0<PX.size S 0 ∧ PX.size S 1/PX.size S 0=B a/B (-a)) :
    let F := XS.family s A
    let e := fun γ => V.errorV s (F γ)
    (∀ γ>0, XS.Tile s A γ (F γ) ∧ e γ=((S.width*γ)/(2+(1+2*s)*(S.width*γ)))^2) ∧
    Tendsto e (𝓝[>] (0:ℝ)) (𝓝[>] 0) ∧
    Tendsto (fun γ => FP.dist s (F γ)/Real.sqrt (e γ)) (𝓝[>] (0:ℝ))
      (𝓝 (OK.sharp s B L a)) ∧
    Tendsto (fun γ => FP.dist s (F γ)/FP.modulus 2 s (e γ)) (𝓝[>] (0:ℝ)) (𝓝 1) :=
  XS.attain hs hq ha ((eligible_iff hs hq ha).mpr h)

variable {ε : ℕ → ℝ}

/-- The shape condition for a moving trapezoid is convergence to one ratio. -/
theorem trapezoid_iff (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L) (hp : LX.Peak B L a)
    {U Γ : ℕ → ℝ} {W : ℕ → Space 2}
    (hf : ∀ᶠ i in atTop, 1≤U i ∧ 0≤Γ i ∧ OK.Placed s (U i) (Γ i) (W i) (F i))
    (hε : Tendsto ε atTop (𝓝[>] 0)) (hb : ∀ᶠ i in atTop, Planar.V.errorV s (F i)≤ε i) :
    Tendsto (fun j => FP.dist s (F j)/FP.modulus 2 s (ε j)) atTop (𝓝 1) ↔
      Tendsto (fun j => Planar.V.errorV s (F j)/ε j) atTop (𝓝 1) ∧
      Tendsto U atTop (𝓝 (B a/B (-a))) ∧
      Tendsto (fun j => W j 0/Real.sqrt (Planar.V.errorV s (F j))) atTop (𝓝 0) := by
  simpa only [singleton (by simpa using hs) hq hp,nhdsSet_singleton] using
    (PZ.trapezoid_iff hs hq hp hf hε hb)
end Planar.XW
