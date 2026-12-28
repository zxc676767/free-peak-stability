import BDNSelect
import BDNDetect
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDN
open Dimension NP OP NJ OQ
variable {n : ℕ} {K A B : Set (Space n)} {p x y : Space n} {a b : Dual n}
  {S : ℕ → Set (Space n)} {ω : Dir n} {ε : ℕ → ℝ}

/-- Artificial contact threshold in the radial normalization. -/
def artificial (A : Set (Space n)) (p : Space n) (e : ℝ) : Set (Dir n) :=
  {ω | 1-e ≤ nu A 0 ω p}

theorem artificial_meas (A : Set (Space n)) (p : Space n) (e : ℝ) :
    NullMeasurableSet (artificial A p e) (σ n) :=
  ((ContinuousLinearMap.apply ℝ ℝ p).continuous.measurable.comp_aemeasurable
    (nu_meas A 0)).nullMeasurableSet_preimage measurableSet_Ici

def point (p : Space n) (e : ℝ) := (1+e) • p
def enlarge (A : Set (Space n)) (p : Space n) (e : ℝ) := IAC.adjoin A (point p e)

theorem threshold (ha : PR.Solid A) (hi : 0∈interior A) (p : Space n) (e : ℝ) :
    ∀ᵐ ω ∂σ n, (ω∈ICW.contact (enlarge A p e) (point p e) ↔ 1≤(1+e)*nu A 0 ω p) := by
  filter_upwards [mask ha hi (point p e)] with ω hω
  rw [show (1+e)*nu A 0 ω p=nu A 0 ω (point p e) by rw [point,map_smul,smul_eq_mul]]
  exact hω

theorem scalar {a : ℕ → ℝ} {b : ℝ} (hb : b≤1)
    (he : ∀ j, ε j∈Ioo (0:ℝ) 1) (ht : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, |a j-b|<ε j/2) :
    ∀ᶠ j in atTop, (1-ε j ≤ a j ↔ b=1) ∧ (1 ≤ (1+ε j)*a j ↔ b=1) := by
  rcases hb.eq_or_lt with rfl|hb
  · filter_upwards [h] with j hj
    obtain ⟨h₁,h₂⟩ := he j
    have hu := (abs_lt.mp hj).1
    rw [eq_self_iff_true]
    exact ⟨iff_true_intro (by linarith only [hu,h₁]),iff_true_intro (by
      nlinarith only [mul_lt_mul_of_pos_left hu (show 0<1+ε j by linarith only [h₁]),
        mul_pos h₁ (sub_pos.mpr h₂)])⟩
  have h₁ := (ht.div_const 2).const_add b
  have h₂ := (ht.const_add 1).mul h₁
  have h₃ := ht.const_sub 1
  simp only [zero_div,add_zero,one_mul,sub_zero] at h₁ h₂ h₃
  filter_upwards [h,h₁.eventually_lt h₃ hb,h₂.eventually_lt_const hb] with j hj h₄ h₅
  have hu : a j < b+ε j/2 := by linarith only [(abs_lt.mp hj).2]
  have hv := mul_lt_mul_of_pos_left hu (show 0<1+ε j from add_pos one_pos (he j).1)
  exact ⟨iff_of_false (not_le.mpr (hu.trans h₄)) hb.ne,
    iff_of_false (not_le.mpr (hv.trans h₅)) hb.ne⟩

def Matched (K : Set (Space n)) (p : Space n) (S : ℕ → Set (Space n)) (ε : ℕ → ℝ) : Prop :=
  ∀ᵐ ω ∂σ n, ∀ᶠ j in atTop,
    (ω∈artificial (S j) p (ε j) ↔ ω∈ICW.contact K p) ∧
    (ω∈ICW.contact (enlarge (S j) p (ε j)) (point p (ε j)) ↔ ω∈ICW.contact K p)

theorem matching (hp : p∈K) (ha : ∀ j, PR.Solid (S j)) (hi : ∀ j, 0∈interior (S j))
    (he : ∀ j, ε j∈Ioo (0:ℝ) 1) (ht : Tendsto ε atTop (𝓝 0))
    (h : ∀ᵐ ω ∂σ n, ∀ᶠ j in atTop, |nu (S j) 0 ω p-nu K 0 ω p|<ε j/2) :
    Matched K p S ε := by
  filter_upwards [h,ae_all_iff.mpr (fun j => threshold (ha j) (hi j) p (ε j))] with ω hω hm
  filter_upwards [scalar (a:=fun j => nu (S j) 0 ω p) (ICW.nu_le_one K ω hp) he ht hω]
    with j hj
  exact ⟨hj.1,(hm j).trans hj.2⟩

end Planar.BDN
