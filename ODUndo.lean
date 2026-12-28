import ODFoot
import ODRepair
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


def undo (s u v : ℝ) (f : Space 2 → ℝ) (e : planeMap) (o b z : Space 2)
    (y : ℝ) (S : Set (Space 2)) :=
  let r := weight s u v (offsetF s u v f) y
  (fun x => factor s u v f y • e.symm (x+(z+(2*r-1) • b)-o)) '' S

theorem recovered (hf : Law s f₀) (hk : 0<slopeF s u v f₀)
    (hc : 0≤offsetF s u v f₀) (o b z : Space 2) (hy : 0<y) :
    undo s u v f₀ e o b z y (positioned s u v f₀ e o b z y) =
      family s u v (level f₀ u) (level f₀ v) y := by
  let d := factor s u v f₀ y
  have hd : 0<d := mul_pos (scale_pos hf hk) (add_pos_of_pos_of_nonneg (T_pos s hy) hc)
  let w := z+(2*weight s u v (offsetF s u v f₀) y-1) • b
  let S := family s u v (level f₀ u) (level f₀ v) y
  change (fun x => d • e.symm (x+w-o)) '' move w (resized S e o d)=S
  ext x
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    simp only [sub_add_cancel]
    exact (resized_mem S e o q d).mp hq
  intro hx
  let q := e (d⁻¹ • x)+o
  have he : d • e.symm (q-o)=x := by simp [q,smul_inv_smul₀ hd.ne']
  exact ⟨q-w,⟨q,(resized_mem S e o q d).mpr (by rwa [he]),rfl⟩,by simp only [sub_add_cancel,he]⟩

def dilation (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (Y l d : ℕ → ℝ) (j : ℕ) :=
  l j+d j/(T s (Y j)+offsetF s u v (F j))

def translation (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (Y l d : ℕ → ℝ)
    (x ξ : ℕ → Space 2) (j : ℕ) :=
  (T s (Y j)+offsetF s u v (F j))⁻¹ • ξ j-dilation s u v F Y l d j • x j

def fitLevel (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (o b₀ : ℕ → Space 2) (z : Space 2)
    (G : ℕ → Profile₂) (a : ℕ → Dual 2 → ℝ) (l d : ℕ → ℝ) (ξ : ℕ → Space 2) (Y : ℕ → ℝ) :=
  imageLevel G (rate s F) (dilation s u v F Y l d)
    (translation s u v F Y l d (foot s u v F o b₀ z) ξ) a

theorem coordinates {r t l d δ : ℝ} (ht : 0<t) (a : ℝ) (x ξ b w : Space 2)
    (hr : r=l+d/t) :
    t • ((1+δ*r) • w+δ • (t⁻¹ • ξ-r • x)+(a/t) • b-x) =
      (a • b+δ • ξ)+((1+δ*l)*t+δ*d) • (w-x) := by
  subst r
  simp only [smul_add,smul_sub,smul_smul]
  have h₁ : t*(1+δ*(l+d/t))=(1+δ*l)*t+δ*d := by field_simp;ring
  have h₂ : t*(δ*t⁻¹)=δ := by field_simp
  have h₃ : t*(a/t)=a := by field_simp
  rw [h₁,h₂,h₃]
  have h₄ : (1+δ*l)*t+δ*d=t*(δ*(l+d/t))+t := by field_simp;ring
  rw [h₄,add_smul,add_smul]
  abel

end Planar.OD
