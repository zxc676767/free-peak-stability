import TFJensen

/-! Normalizing the two remaining rays, linear scaling of both
quantities on the resulting segment, and exclusion of mixed rays. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {R S X Y w l p : ℝ → ℝ} {a b t x y C θ : ℝ} {n : ℕ}

def Mix (I : Set ℝ) (n : ℕ) (w X : ℝ → ℝ) (a θ : ℝ) : Prop :=
  ∀ t ∈ I, X t = θ*U I n w a t + (1-θ)*T I n w t

def Equality (I : Set ℝ) (n : ℕ) (w l X : ℝ → ℝ) (C : ℝ) : Prop :=
  EqOn X (T I n w) I ∨
  ∃ a ∈ insert 0 I, D I n w (U I n w a) = C*d I n w l (U I n w a) ∧
    ∃ θ ∈ Ioc (0:ℝ) 1, (n = 1 ∨ θ = 1) ∧ Mix I n w X a θ

theorem Mix.scale (e : Mix I n w X a θ) (hd : Dom I) (hp : 0 ≤ θ) (l : ℝ → ℝ) :
    D I n w X = θ*D I n w (U I n w a) ∧ d I n w l X = θ*d I n w l (U I n w a) := by
  have he (t) (ht : t ∈ I) : T I n w t-X t = θ*(T I n w t-U I n w a t) := by
    rw [e t ht]; ring
  constructor
  · rw [D,D,← mul_div_assoc,← integral_const_mul]
    congr 1
    apply setIntegral_congr_fun hd.isOpen.measurableSet
    intro t ht
    dsimp only
    rw [he t ht,abs_mul,abs_of_nonneg hp,mul_assoc]
  rw [d,d,← integral_const_mul]
  apply setIntegral_congr_fun hd.isOpen.measurableSet
  intro t ht
  dsimp only
  rw [he t ht]
  ring

theorem Equality.suffices (he : Equality I n w l X C) (hd : Dom I) :
    D I n w X = C*d I n w l X := by
  rcases he with h|⟨a,_,ha,θ,hθ,_,hm⟩
  · have hx : Mix I n w X 0 0 := fun t ht => by simp [h ht]
    obtain ⟨h₁,h₂⟩ := hx.scale hd le_rfl l
    rw [h₁,h₂,zero_mul,zero_mul,mul_zero]
  obtain ⟨h₁,h₂⟩ := hm.scale hd hθ.1.le l
  rw [h₁,h₂,ha,mul_left_comm]

namespace Model
variable (h : Model I n w l)
include h

theorem normalize {A B : ℝ} (hm : mass I w X = 1) (ha : a ∈ insert 0 I)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (he : ∀ t ∈ I, X t = A*t^n+B*clip n a t) :
    ∃ θ ∈ Icc (0:ℝ) 1, Mix I n w X a θ := by
  have hh : A*J I n w + B*mass I w (clip n a) = 1 := by
    rw [J,mass,mass,← integral_const_mul,← integral_const_mul,
      ← integral_add (h.pow_int.integrable.const_mul A) ((h.clip_int a).integrable.const_mul B),
      ← hm,mass]
    apply setIntegral_congr_fun h.dom.isOpen.measurableSet
    intro t ht
    dsimp only
    rw [he t ht]
    ring
  have hv := h.mass_pos ha
  refine ⟨B*mass I w (clip n a),⟨mul_nonneg hB hv.le,?_⟩,?_⟩
  · linarith only [hh,mul_nonneg hA h.J_pos.le]
  intro t ht
  rw [he t ht,show 1-B*mass I w (clip n a) = A*J I n w by linarith only [hh],U,T,
    mul_assoc B,mul_div_cancel₀ _ hv.ne',mul_assoc A,mul_div_cancel₀ _ h.J_pos.ne',add_comm]

theorem no_mixed (hr : Adm I R) (ha : a ∈ insert 0 I) (ht : θ ∈ Ioc (0:ℝ) 1)
    (he : Mix I n w (fun t => R t^n) a θ) : n = 1 ∨ θ = 1 := by
  by_contra! hh
  have hn : 1 < n := lt_of_le_of_ne h.dim (Ne.symm hh.1)
  have ht' := lt_of_le_of_ne ht.2 hh.2
  have hp := div_pos (sub_pos.mpr ht') h.J_pos
  have hq := mul_pos ht.1 (h.plateau_pos ha)
  apply no_mixed_tail h.dom hr hn ha hp hq
  intro t h₁ h₂
  have he' := he t h₁
  dsimp only at he'
  rw [he',h.plateau_eq ha h₁ h₂,T]
  ring

end Model

end Planar.TF
