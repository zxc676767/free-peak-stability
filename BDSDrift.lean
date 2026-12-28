import BDSScalar
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BDS
open Ref XT YH ICZ BCL
variable {N : ℕ} {s c h r t u v d z : ℝ} {f g : ℝ → ℝ}


/-- Price and derivative at a single signed residual. -/
def amount (N : ℕ) (s c h r : ℝ) :=
  charge (price N s (-c)) (negPrice N s c h) r

def drift (N : ℕ) (s c h r : ℝ) :=
  charge (q N s-a N s (-c)) (BCJ.negSlope N s c h) r

theorem forward (hr : 0≤r) (N : ℕ) (s c h : ℝ) :
    amount N s c h r = r*price N s (-c) ∧
    drift N s c h r = r*(q N s-a N s (-c)) ∧
    move N s c h r = r*a N s (-c) := by
  simp [amount,drift,move,charge,hr,neg_nonpos.mpr hr]

theorem inward (hr : r<0) (hh : h≠0) (N : ℕ) (s c : ℝ) :
    amount N s c h r = (-r)*price N s c ∧
    drift N s c h r = (-r)*(a N s c-q N s) ∧
    move N s c h r = r*a N s c := by
  simp [amount,drift,move,charge,hr.le,neg_nonneg.mpr hr.le,not_le.mpr hr,hh,
    negPrice,BCJ.negSlope]

theorem touching (hr : r<0) (N : ℕ) (s c : ℝ) :
    amount N s c 0 r = (-r)*priceStar N s c ∧
    drift N s c 0 r = (-r)*(aStar N s c-q N s) ∧
    move N s c 0 r = r*BBY.depth N s c := by
  simp [amount,drift,move,charge,hr.le,neg_nonneg.mpr hr.le,not_le.mpr hr,
    negPrice,BCJ.negSlope,BBY.depth,div_eq_mul_inv]

theorem adjusted (hn : 1<N) (hs : 0<1+(N:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (h r : ℝ) :
    let v := move N s c h r
    r*q N s-v-depth h v/N = drift N s c h r := by
  dsimp only
  rcases le_or_gt 0 r with hr|hr
  · obtain ⟨_,hd,he⟩ := forward hr N s c h
    have hp := mul_nonneg hr (a_pos hs (YJ.flip hc)).le
    rw [hd,he,depth,max_eq_right (neg_nonpos.mpr hp),ite_self]
    ring
  by_cases hh : h=0
  · subst h
    obtain ⟨_,hd,he⟩ := touching hr N s c
    have ht := mul_neg_of_neg_of_pos hr (BBY.depth_pos hn hs hc)
    have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    rw [hd,he,depth,if_pos rfl,max_eq_left (neg_nonneg.mpr ht.le),
      ←BBY.slope_depth hn hs,BBY.slope]
    field_simp
    ring
  obtain ⟨_,hd,he⟩ := inward hr hh N s c
  rw [hd,he,depth,if_neg hh]
  ring

end Planar.BDS
