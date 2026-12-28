import IDEOpt
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDE
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e P Q Z : ℝ}

variable {Ω : Type*} {C : Set Ω}

def Zpart (C : Set Ω) (R : Ω → ℝ) := C.indicator (fun ω => max (-R ω) 0)
def Npart (C : Set Ω) (R : Ω → ℝ) := Cᶜ.indicator (fun ω => max (-R ω) 0)
def alpha (n : ℕ) (s c : ℝ) (C : Set Ω) (R : Ω → ℝ) (ω : Ω) :=
  max (R ω) 0*a n s c-Npart C R ω*a n s (-c)
def gamma (n : ℕ) (s c : ℝ) (C : Set Ω) (R : Ω → ℝ) (ω : Ω) :=
  -(Zpart C R ω*aStar n s (-c))
def Allowed (C : Set Ω) (ω : Ω) (b v : ℝ) := if ω∈C then 0≤b ∧ v≤0 else v=0
def charge (n : ℕ) (s c : ℝ) (C : Set Ω) (R : Ω → ℝ) (ω : Ω) :=
  payoff n s c (max (R ω) 0) (Npart C R ω) (Zpart C R ω)

theorem admissible (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (C : Set Ω) (R : Ω → ℝ) (ω : Ω) :
    Allowed C ω (alpha n s c C R ω) (gamma n s c C R ω) := by
  by_cases he : ω∈C
  · simp [Allowed,he,alpha,gamma,Zpart,Npart]
    exact ⟨mul_nonneg (le_max_right _ _) (a_pos hs hc).le,
      mul_nonneg (le_max_right _ _) (mul_pos (factor_pos hn hs)
        (a_pos (reduced_pos hn hs) (YJ.flip hc))).le⟩
  · simp [Allowed,gamma,Zpart,he]

theorem point (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (R : Ω → ℝ) {ω : Ω} (ha : Allowed C ω b v) :
    charge n s c C R ω ≤ IDB.cost n s c (R ω) b v ∧
    (IDB.cost n s c (R ω) b v = charge n s c C R ω ↔
      b=alpha n s c C R ω ∧ v=gamma n s c C R ω) := by
  unfold charge payoff alpha gamma Npart Zpart
  rcases le_or_gt 0 (R ω) with hr|hr
  · simpa [Set.indicator,max_eq_left hr,max_eq_right (neg_nonpos.mpr hr)] using
      IDB.positive hn hs hc hr b v
  by_cases he : ω∈C
  · simp only [Allowed,he,if_true] at ha
    simpa [he,max_eq_right hr.le,max_eq_left (neg_nonneg.mpr hr.le)] using
      IDB.negative hn hs (formula hn hs) hc hr ha.1 v
  · have hu := IDB.positive hn hs (YJ.flip hc) (neg_nonneg.mpr hr.le) (-b) (-v)
    rw [IDB.reflected] at hu
    simpa [he,max_eq_right hr.le,max_eq_left (neg_nonneg.mpr hr.le),neg_eq_iff_eq_neg] using hu
end Planar.IDE