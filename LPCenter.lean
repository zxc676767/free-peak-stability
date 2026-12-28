import LPUnique

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

open Dimension KL.Plane
variable {K P J B T : Set (Space 2)} {R p k g : ℝ}

def move (u : Space 2) (B : Set (Space 2)) := (fun x => x-u) '' B

theorem move_mem {u : Space 2} (hu : u∈B) : 0∈move u B := ⟨u,hu,sub_self _⟩

theorem move_body (h : LH.Body B) (u : Space 2) : LH.Body (move u B) := by
  refine ⟨h.compact.image (continuous_id.sub continuous_const),?_,h.nonempty.image _⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb he
  refine ⟨a • x + b • y,h.convex hx hy ha hb he,?_⟩
  have he' : a • u + b • u = u := by rw [← add_smul,he,one_smul]
  simp only [smul_sub]
  nth_rw 1 [← he']
  abel

theorem move_vol (B : Set (Space 2)) (u : Space 2) : volume.real (move u B)=volume.real B := by
  unfold move
  simp only [sub_eq_add_neg,add_comm _ (-u),PR.vol_translate]

theorem move_mixed (A B : Set (Space 2)) (u : Space 2) :
    Plane.mixed A (move u B) = Plane.mixed A B := by
  have he : A + move u B = move u (A+B) := by
    ext w
    constructor
    · rintro ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨x+y,Set.add_mem_add hx hy,by simp [add_sub_assoc]⟩
    rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨x,hx,y-u,⟨y,hy,rfl⟩,by simp [add_sub_assoc]⟩
  rw [Plane.mixed,he,move_vol,move_vol,Plane.mixed]

theorem recenter (h₀ : (0:Space 2) ∈ T)
    {z : Space 2} (h : P+J=(fun x => z+x) '' T) :
    ∃ u∈P, ∃ v∈J, move u P + move v J = T := by
  have hz : z∈P+J := by rw [h];exact ⟨0,h₀,add_zero z⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := hz
  refine ⟨u,hu,v,hv,?_⟩
  ext x
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    have he := Set.add_mem_add ha hb
    rw [h] at he
    obtain ⟨w,hw,hx⟩ := he
    change u+v+w = a+b at hx
    have ht : a-u+(b-v)=w := by
      calc
        _ = a+b-(u+v) := by abel
        _ = w := by rw [← hx];abel
    change a-u+(b-v) ∈ T
    rwa [ht]
  intro hx
  have he : u+v+x∈P+J := by rw [h];exact ⟨x,hx,rfl⟩
  obtain ⟨a,ha,b,hb,he⟩ := he
  change a+b = u+v+x at he
  refine ⟨a-u,⟨a,ha,rfl⟩,b-v,⟨b,hb,rfl⟩,?_⟩
  calc
    _ = a+b-(u+v) := by abel
    _ = x := by rw [he];abel

end Planar.LP
