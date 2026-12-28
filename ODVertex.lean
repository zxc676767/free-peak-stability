import ODUndo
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


def apex (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (m : ℕ → planeMap)
    (b₀ ξ : ℕ → Space 2) (j : ℕ) :=
  JGTV.scale s u v (F j) • (m j).symm
    (shiftAt s u v (offsetF s u v (F j)) • b₀ j + rate s F j • ξ j)

def shape (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (m : ℕ → planeMap)
    (x : ℕ → Space 2) (G : ℕ → Profile₂) (a : ℕ → Dual 2 → ℝ) (j : ℕ) :=
  (fun w => JGTV.scale s u v (F j) • (m j).symm (w-x j)) ''
    slice (G j) (rate s F j) (a j)

def radiusAt (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (l d : ℕ → ℝ) (j : ℕ) (y : ℝ) :=
  (1+rate s F j*l j)*(T s y+offsetF s u v (F j))+rate s F j*d j

def coneLayer (p : Space 2) (D : Set (Space 2)) (t : ℝ) :=
  (fun x => p+t • x) '' D

theorem one_apex (h : Roots 2 s u v) (G : ℕ → Profile₂) (a : ℕ → Dual 2 → ℝ)
    (l d : ℕ → ℝ) (ξ : ℕ → Space 2) (m : ℕ → planeMap) (o b₀ : ℕ → Space 2)
    (z : Space 2) (Y : ℕ → ℝ) (j : ℕ)
    (hc : 0≤offsetF s u v (F j)) (hy : 0<Y j) :
    undo s u v (F j) (m j) (o j) (b₀ j) z (Y j) (fitLevel s u v F o b₀ z G a l d ξ Y j) =
      coneLayer (apex s u v F m b₀ ξ j) (shape s u v F m (foot s u v F o b₀ z) G a j)
        (radiusAt s u v F l d j (Y j)) := by
  let c := offsetF s u v (F j)
  let t := T s (Y j)+c
  let x := foot s u v F o b₀ z j
  let k := JGTV.scale s u v (F j)
  let r := dilation s u v F Y l d j
  let δ := rate s F j
  let B := shiftAt s u v c
  have ht : 0<t := add_pos_of_pos_of_nonneg (T_pos s hy) hc
  have he : z+(2*weight s u v c (Y j)-1) • b₀ j-o j=(B/t) • b₀ j-x := by
    rw [split_weight h hy hc,add_smul]
    unfold B t x foot angle leanAt
    dsimp [c]
    abel
  simp only [undo,fitLevel,imageLevel,coneLayer,shape,image_image]
  apply congrArg (fun g : Space 2 → Space 2 => g '' slice (G j) (rate s F j) (a j))
  funext w
  change (k*t) • (m j).symm ((1+δ*r) • w + δ • (t⁻¹ • ξ j-r • x) +
    (z+(2*weight s u v c (Y j)-1) • b₀ j)-o j) =
      k • (m j).symm (B • b₀ j+δ • ξ j)+((1+δ*l j)*t+δ*d j) • (k • (m j).symm (w-x))
  rw [add_sub_assoc,he,← add_sub_assoc]
  rw [mul_smul,← map_smul,coordinates ht B x (ξ j) (b₀ j) w (r:=r) (l:=l j) (d:=d j) rfl,
    map_add,map_smul,smul_add,smul_comm k]

end Planar.OD
