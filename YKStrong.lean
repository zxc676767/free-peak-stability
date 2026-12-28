import YKResult
import YRTrial
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YK
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β k₀ δ ε M : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F G : Dir n → ℝ} {ω : Dir n} {p : Dual n}

open YR
variable {U V : ℕ → Dir n → ℝ}

theorem strong_add (hu : Strong U F) (hv : Strong V G) :
    Strong (fun j ω => U j ω+V j ω) (fun ω => F ω+G ω) := by
  refine (hu.sub (hv.scale (tendsto_const_nhds (x:=(-1:ℝ))))).congr
    (Eventually.of_forall fun _ _ => ?_) (fun _ => ?_) <;> ring

theorem strong_abs (hu : Strong U F) :
    Strong (fun j ω => |U j ω|) (fun ω => |F ω|) := by
  refine ⟨hu.seq.mono (fun j hj => hj.abs),hu.lim.abs,?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ?_ hu.error
  filter_upwards [hu.seq] with j hj
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (hj.sub hu.lim).abs (Eventually.of_forall fun _ => abs_abs_sub_abs_le_abs_sub _ _)

theorem strong_hi (hu : Strong U F) :
    Strong (fun j ω => max (U j ω) 0) (fun ω => max (F ω) 0) := by
  have he (w : ℝ) : 1/2*(w+|w|)=max w 0 := by
    rcases le_total w 0 with h|h
    · rw [max_eq_right h,abs_of_nonpos h];ring
    rw [max_eq_left h,abs_of_nonneg h];ring
  exact ((strong_add hu (strong_abs hu)).scale (tendsto_const_nhds (x:=(1:ℝ)/2))).congr
    (Eventually.of_forall fun _ _ => he _) (fun _ => he _)

theorem strong_lo (hu : Strong U F) :
    Strong (fun j ω => min (U j ω) 0) (fun ω => min (F ω) 0) := by
  have he (w : ℝ) : w-max w 0=min w 0 := by
    rcases le_total w 0 with h|h
    · rw [max_eq_right h,min_eq_left h,sub_zero]
    rw [max_eq_left h,min_eq_right h,sub_self]
  exact (hu.sub (strong_hi hu)).congr (Eventually.of_forall fun _ _ => he _) (fun _ => he _)

theorem strong_hull (hn : 0<n)
    (hs : ∀ᶠ j in atTop, PR.Solid (S j) ∧ 0∈interior (S j))
    (hh : ∀ᶠ j in atTop, PR.Solid (H j) ∧ 0∈interior (H j))
    (hd : ∀ j, 0<d j)
    (h : Strong (fun j ω => (power (S j) ω-power (H j) ω)/((n:ℝ)*d j)) F)
    (he : Tendsto (fun j => volume.real (upper (S j) (H j) \ (S j∪H j))/d j) atTop (𝓝 0)) :
    Strong (fun j ω => (power (upper (S j) (H j)) ω-power (H j) ω)/((n:ℝ)*d j))
      (fun ω => max (F ω) 0) ∧
    Strong (fun j ω => (power (S j∩H j) ω-power (H j) ω)/((n:ℝ)*d j))
      (fun ω => min (F ω) 0) := by
  have hp (j) : 0<(n:ℝ)*d j := mul_pos (by positivity) (hd j)
  have h₀ : Strong (fun j => excess (S j) (H j) ((n:ℝ)*d j)) (fun _ => 0) := by
    refine ⟨?_,integrable_zero _ _ _,he.congr' ?_⟩
    · filter_upwards [hs,hh] with j hj hj'
      exact (excess_mass hn hj.1 hj.2 hj'.1 hj'.2 _).1
    filter_upwards [hs,hh] with j hj hj'
    simp only [sub_zero,abs_of_nonneg (positive hj.1 hj.2 hj'.1 hj'.2 (hp j) _)]
    rw [(excess_mass hn hj.1 hj.2 hj'.1 hj'.2 _).2,mul_comm (n:ℝ) (d j),←div_div,
      mul_div_cancel₀ _ (show (n:ℝ)≠0 by positivity)]
  constructor
  · refine (strong_add (strong_hi h) h₀).congr (Eventually.of_forall fun j ω => ?_)
      (fun _ => add_zero _)
    rw [excess]
    rcases le_total (power (S j) ω) (power (H j) ω) with h|h
    · rw [max_eq_right h,max_eq_right (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr h) (hp j).le),zero_add]
    rw [max_eq_left h,max_eq_left (div_nonneg (sub_nonneg.mpr h) (hp j).le),←add_div]
    ring
  refine (strong_lo h).congr ?_ (fun _ => rfl)
  filter_upwards [hs,hh] with j hj hj'
  intro ω
  rw [power_meet hj.1 hj.2 hj'.1 hj'.2]
  rcases le_total (power (S j) ω) (power (H j) ω) with h|h
  · rw [min_eq_left h,min_eq_left (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) (hp j).le)]
  rw [min_eq_right h,min_eq_right (div_nonneg (sub_nonneg.mpr h) (hp j).le),sub_self,zero_div]

end Planar.YK
