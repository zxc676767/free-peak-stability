import PRConverse
import BLModel

/-! Profile correspondence in transformed time. This formulation gives
the positive open interval exactly, including negative powers. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.PR
open Dimension Ref CX BP ND BL
variable {n : ℕ} {s m x y : ℝ} {F R : ℝ → ℝ} {f : Space n → ℝ}

theorem time_pos (hx : x ∈ BP.interval s) : 0 < BP.time s x := by
  apply (T_strict s).lt_iff_lt.mp
  rw [T_zero,T_time hx]
  exact hx.1

theorem domain_convex (s : ℝ) : Convex ℝ (BP.interval s) := by
  intro x hx y hy a b ha hb he
  simp only [smul_eq_mul]
  constructor
  · rcases ha.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_add]
      rw [← h,zero_add] at he
      rw [he,one_mul]
      exact hy.1
    exact add_pos_of_pos_of_nonneg (mul_pos h hx.1) (mul_nonneg hb hy.1.le)
  · let u := max (s*x) (s*y)
    have hu : u < 1 := max_lt hx.2 hy.2
    calc
      _ = a*(s*x)+b*(s*y) := by ring
      _ ≤ a*u+b*u := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = u := by rw [← add_mul,he,one_mul]
      _ < _ := hu

theorem from_arc (h : Arc s F) :
    (∀ t ∈ BP.interval s, 0 < F (BP.time s t)) ∧
    MonotoneOn (fun t => F (BP.time s t)) (BP.interval s) ∧
    ConcaveOn ℝ (BP.interval s) (fun t => F (BP.time s t)) := by
  refine ⟨fun _ ht => h.pos _ (time_pos ht),?_,domain_convex s,?_⟩
  · intro x hx y hy he
    apply h.mono (time_pos hx) (time_pos hy)
    rw [time_le hx,T_time hy]
    exact he
  intro x hx y hy a b ha hb he
  have ht := domain_convex s hx hy ha hb he
  exact h.chord _ _ _ _ _ (time_pos hx) (time_pos hy) (time_pos ht) ha hb he
    (by rw [T_time hx,T_time hy,T_time ht]; rfl)

theorem profile_direct (hn : 0 < n) (hf : Law s f) :
    ∃ R, (∀ t ∈ BP.interval s, 0 < R t) ∧ MonotoneOn R (BP.interval s) ∧
      ConcaveOn ℝ (BP.interval s) R ∧
      (∀ t ∈ BP.interval s, M f * volume.real (level f (BP.time s t)) = (R t)^n) ∧
      (∀ y > 0, p (sampling f) (information f) y = Real.exp (-y) * (R (T s y))^n) ∧
      (∫ y in Ioi (0:ℝ), Real.exp (-y) * (R (T s y))^n) = 1 := by
  letI := hf.sampling_prob
  obtain ⟨F,hF,he⟩ := info_arc hf hn
  obtain ⟨hp,hm,hc⟩ := from_arc hF
  refine ⟨_,hp,hm,hc,?_,?_,?_⟩
  · intro t ht
    rw [← he _ (time_pos ht),tilt_info hf]
  · intro y hy
    rw [p,he _ hy,time_T]
  have hh := BL.profile_moment (k:=1) (F:=F) (n:=n) (info_nn hf)
    (fun y hy => by rw [he y hy,div_one]) 0
  simp only [time_T]
  simpa only [pow_zero,mul_one,div_one,p_mass _ (info_meas hf),moment] using hh.symm

end Planar.PR
