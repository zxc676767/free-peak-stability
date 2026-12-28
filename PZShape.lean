import PZResult
import PXResult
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

def Shape (X : Set (Space 2)) (y : Space 2) (B L : ℝ → ℝ) (a : ℝ) :=
  ∃ e : KG.E ≃L[ℝ] Space 2, MeasurePreserving e volume volume ∧
    (∀ z, ‖e z‖^2=z.1^2+z.2^2) ∧
    ∃ (d : ℝ) (S : KG.Profile (e ⁻¹' X)), 0<d ∧ PX.Parallel S d (B a) (L (-a)) ∧
      PX.Located S (e.symm y).1 d (B a) (B (-a)) (L (-a))

theorem shape (hs : 0<1+((2:ℕ):ℝ)*s)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (hx : x∈(prof hk hz).body) (hq : LB.QData s B L) (ha : LX.Peak B L a)
    (hp : PK.Polar s (prof hk hz) x l₀)
    (hc : Certificate s u v (prof hk hz) X x U B L a l₀) : Shape X (z+x) B L a := by
  obtain ⟨he,P,J,hj,_,hr,_,⟨b,d,hb,hP⟩,_⟩ := hc
  have hi := pressure hs hl hk hz hx hq hp (by rw [he];exact ha.1)
  simp only [he] at hi
  obtain ⟨e₀,_⟩ := KL.Plane.coordinates₂
  obtain ⟨M,hm⟩ := PG.representation (prof hk hz) e₀
  have hv := hl.2.2.2.2.2.2.1
  have ht := PX.classify (by simpa using hs) hq ha hk hv (show z+x∈X from hx) hj hP hb
    (hm.surface _) hi.weight ((PG.repr_iff hm P).mpr hr) (hi.data hm hv).2
  obtain ⟨e,hee,hn,_,S,hs',hl'⟩ := ht
  exact ⟨e,hee,hn,_,S,norm_pos_iff.mpr (sub_ne_zero.mpr hb.symm),hs',hl'⟩

theorem shape_of_saturation (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (hx : x∈(prof hk hz).body) (hq : LB.QData s B L) (ha : LX.Peak B L a)
    (hun : ∀ t, LX.Peak B L t → t=a)
    (ht : Tendsto (foot s u v F o w z) atTop (𝓝 x)) (hm : FlatMid s u v F m o)
    (he : Tendsto (fun j => FP.dist s (F j)/rate s F j) atTop (𝓝 (OK.sharp s B L a))) :
    Shape X (z+x) B L a := by
  obtain ⟨_,hp,hc⟩ := saturated hs h hl hk hz hx hq ha hun ht hm he
  exact shape hs hl hk hz hx hq ha hp hc
end Planar.PZ
