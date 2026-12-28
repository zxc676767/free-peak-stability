import ODCommon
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


def tilt (s u v c : ℝ) := -(T s u+c)/(T s v-T s u)
def leanAt (s u v c : ℝ) := 2*tilt s u v c-1
def shiftAt (s u v c : ℝ) := 2*(T s u+c)*(T s v+c)/(T s v-T s u)

theorem split_weight (h : Roots 2 s u v) (hy : 0<y) (hc : 0≤c) :
    2*weight s u v c y-1=leanAt s u v c+shiftAt s u v c/(T s y+c) := by
  have hd := sub_pos.mpr (T_strict s h.hi)
  have ht := add_pos_of_pos_of_nonneg (T_pos s hy) hc
  unfold weight leanAt tilt shiftAt frac
  field_simp
  ring

theorem monotonicity (hf : Law s f₀) (h : Roots 2 s u v) (hk : 0<slopeF s u v f₀)
    (hc : 0≤offsetF s u v f₀) (o : Space 2) (p : Dual 2) :
    let t := tilt s u v (offsetF s u v f₀)
    p o ≤ t*supVal (LU.normalized f₀ u e o) p+(1-t)*supVal (LU.normalized f₀ v e o) p := by
  intro t
  let a := T s u+offsetF s u v f₀
  let b := T s v+offsetF s u v f₀
  let k := JGTV.scale s u v f₀
  let d := T s v-T s u
  have ha : 0<a := add_pos_of_pos_of_nonneg (T_pos s h.lo) hc
  have hb : 0<b := add_pos_of_pos_of_nonneg (T_pos s (h.lo.trans h.hi)) hc
  have hp : 0<k := scale_pos hf hk
  have hd : 0<d := sub_pos.mpr (T_strict s h.hi)
  have hi := PR.level_solid hf h.lo
  have hj := PR.level_solid hf (h.lo.trans h.hi)
  rw [root hf h hk hc o (Or.inl rfl),root hf h hk hc o (Or.inr rfl),
    factor,factor,resized_support hi (mul_pos hp ha),resized_support hj (mul_pos hp hb)]
  have H : 1-t=b/d := by
    have he : b=d+a := by unfold a b d;ring
    change 1- -a/d = b/d
    rw [he];field_simp
  have h₁ (x : ℝ) : t*(x/(k*a))= -x/(k*d) := by
    change -a/d*(x/(k*a))=_
    field_simp;ring
  have h₂ (x : ℝ) : (1-t)*(x/(k*b))= x/(k*d) := by rw [H];field_simp;ring
  let P := p.comp e.toContinuousLinearMap
  have hh : supVal (level f₀ u) P ≤ supVal (level f₀ v) P :=
    NL.ht_mono hi hj (PR.nested hf h.hi.le) P
  change p o ≤ t*(p o+supVal (level f₀ u) P/(k*a))+(1-t)*(p o+supVal (level f₀ v) P/(k*b))
  rw [mul_add t,mul_add (1-t),h₁,h₂,neg_div]
  linarith only [div_le_div_of_nonneg_right hh (mul_pos hp hd).le]

def angle (s u v : ℝ) (F : ℕ → Space 2 → ℝ) j := tilt s u v (offsetF s u v (F j))

def foot (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (o b₀ : ℕ → Space 2) (z : Space 2) j :=
  o j-z-(2*angle s u v F j-1) • b₀ j

def wall (s u v : ℝ) (F : ℕ → Space 2 → ℝ) (m : ℕ → planeMap) (o b₀ : ℕ → Space 2) :=
  read (fun i => LU.normalized (F i) u (m i) (o i))
    (fun i => LU.normalized (F i) v (m i) (o i)) b₀ (rate s F) (angle s u v F)

end Planar.OD
