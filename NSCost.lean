import NSResult
import NTResult
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NS
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}
variable {K : ℝ → Set (Space n)} {U : ℕ → ℝ → Set (Space n)}

def amplitude (s : ℝ) (K : ℝ → Set (Space n)) :=
  (BP.moment 1 (sect s K) 0)⁻¹

def energy (s : ℝ) (K : ℝ → Set (Space n)) :=
  FG.vgap n s (BP.moment 1 (sect s K))

def loss (s : ℝ) (K : ℝ → Set (Space n)) (p : Space n) (C : Set (Space n)) :=
  let a := amplitude s K
  (∫ y, HG.delta (if 0<y then K (T s y) else ∅) (gaugeSection s a C p y) *
    (a*Real.exp (-y)))/2

def price (s : ℝ) (K : ℝ → Set (Space n)) :=
  sInf {x | ∃ p : Space n, ∃ C : Set (Space n), PR.Solid C ∧ 0∈C ∧ NT.poly C ∧ loss s K p C = x}

theorem match_cost (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Flow K)
    (hc : PR.Solid C) (h₀ : 0∈C) (p : Space n) :
    BL.tv (density s K) (NT.model s C p) = loss s K p C := by
  obtain ⟨hf,_,hl⟩ := realize hn hs h
  have hg := (NT.model_law hn hs hc h₀ p).1
  let f := density s K
  have ha : M f = amplitude s K := (parameters hn hs h).2.1
  have ht := (HI.height_tv hf.M_eq.1 hf hg).2
  unfold loss
  dsimp only
  rw [←ha,eq_div_iff (by norm_num : (2:ℝ)≠0),mul_comm,←ht]
  apply integral_congr_ae
  filter_upwards [gaugeSection_eq hs hf.M_eq.1 hc h₀ p,
    show ∀ᵐ y : ℝ, y ≠ 0 from by rw [ae_iff];simp] with y hy hy'
  rw [HI.gap_slice hf.M_eq.1 hf hg,hy]
  have he : (if 0<y then K (T s y) else ∅) = level f y := by
    rcases lt_or_gt_of_ne hy' with h'|h'
    · rw [if_neg (not_lt.mpr h'.le)]
      symm
      apply Set.eq_empty_of_forall_not_mem
      intro x hx
      have hd := lt_mul_of_one_lt_right hf.M_eq.1 (Real.one_lt_exp_iff.mpr (neg_pos.mpr h'))
      exact (not_le.mpr hd) (le_trans hx (hf.M_eq.2 x))
    rw [if_pos h']
    exact (hl y h'.le).symm
  rw [he]
  rfl

theorem price_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Flow K) :
    FP.dist s (density s K) = price s K := by
  rw [NT.restrict_gauges hn hs (realize hn hs h).1,price]
  apply congrArg sInf
  ext x
  constructor
  · rintro ⟨p,C,hc,h₀,hP,he⟩
    exact ⟨p,C,hc,h₀,hP,(match_cost hn hs h hc h₀ p).symm.trans he⟩
  · rintro ⟨p,C,hc,h₀,hP,he⟩
    exact ⟨p,C,hc,h₀,hP,(match_cost hn hs h hc h₀ p).trans he⟩
end Planar.NS
