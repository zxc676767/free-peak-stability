import MellinCapEval

/-! A counterexample to the normalized Mellin extension for κ = 1/3.
The regularized branch, the value at zero and the positive branch all
agree with the same cubic after normalization. -/
noncomputable section
open MeasureTheory Set
namespace Planar.MellinCap

def kernel (f : ℝ → ℝ) (p t : ℝ) :=
  t^(p-1) * (if p < 0 then f t-f 0 else f t)

def normalized (f : ℝ → ℝ) (p : ℝ) :=
  if p = 0 then f 0 else
    (p+1)*(p+2)*(p+3)/6 * (p*(∫ t in Ioi (0:ℝ), kernel f p t))

def endpoint (f : ℝ → ℝ) := sInf {p : ℝ | -1 < p ∧ 0 < normalized f p}

variable {p : ℝ}

theorem integrable (hp : -1 < p) (hne : p ≠ 0) :
    IntegrableOn (kernel phi p) (Ioi 0) ∧
      p*(∫ t in Ioi (0:ℝ), kernel phi p t) = Cubic.radial p := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [show kernel phi p = correction p by ext; simp [kernel,correction,h]]
    exact correction_eval ⟨hp,h⟩
  · rw [show kernel phi p = ordinary p by ext; simp [kernel,ordinary,not_lt.mpr h.le]]
    exact ordinary_eval h

theorem normalized_eq (hp : -1 < p) : normalized phi p = Cubic.P p := by
  by_cases h : p = 0
  · subst p
    norm_num [normalized,phi_zero,Cubic.P]
  · rw [normalized,if_neg h,(integrable hp h).2,Cubic.radial_eval hp]

theorem normalized_pos (hp : -1 < p) : 0 < normalized phi p :=
  (Cubic.P_pos hp).trans_eq (normalized_eq hp).symm

theorem endpoint_eq : endpoint phi = -1 := by
  have he : {p : ℝ | -1 < p ∧ 0 < normalized phi p} = Ioi (-1) :=
    Set.ext fun _ => ⟨And.left,fun h => ⟨h,normalized_pos h⟩⟩
  rw [endpoint,he,csInf_Ioi]

theorem midpoint :
    1024000^2 * (normalized phi (-39/40)*normalized phi (-37/40)
      - (normalized phi (-38/40))^2) = 109987 := by
  rw [normalized_eq (by norm_num : (-1:ℝ)< -39/40),
    normalized_eq (by norm_num : (-1:ℝ)< -37/40),
    normalized_eq (by norm_num : (-1:ℝ)< -38/40)]
  exact Cubic.midpoint_gap

theorem not_log_concave {S : Set ℝ} (hS : Ioo (-1:ℝ) 0 ⊆ S) :
    ¬ ConcaveOn ℝ S (fun p => Real.log (normalized phi p)) := by
  intro h
  have h1 := normalized_pos (by norm_num : (-1:ℝ)< -39/40)
  have h2 := normalized_pos (by norm_num : (-1:ℝ)< -37/40)
  have h3 := normalized_pos (by norm_num : (-1:ℝ)< -38/40)
  have hlog := Real.log_lt_log (pow_pos h3 2)
    (show normalized phi (-38/40)^2 < normalized phi (-39/40)*normalized phi (-37/40)
      by linarith only [midpoint])
  rw [Real.log_pow,Real.log_mul h1.ne' h2.ne',Nat.cast_ofNat] at hlog
  have hm := h.2 (hS (show (-39/40:ℝ) ∈ Ioo (-1:ℝ) 0 by constructor <;> norm_num))
    (hS (show (-37/40:ℝ) ∈ Ioo (-1:ℝ) 0 by constructor <;> norm_num))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hm
  rw [show (1/2:ℝ)*(-39/40)+1/2*(-37/40) = -38/40 by norm_num] at hm
  linarith only [hm,hlog]

theorem remark83 :
    (∀ t, 0 ≤ phi t) ∧ Integrable phi ∧ 0 < phi 0 ∧
    HasDerivWithinAt phi (-(27/4)) (Ici 0) 0 ∧
    {t | 0 < phi t} = Icc (0:ℝ) 1 ∧
    (∀ t, 0 < phi t → phi t ^ (1/3:ℝ) = 3/2-t) ∧
    ConcaveOn ℝ {t | 0 < phi t} (fun t => phi t ^ (1/3:ℝ)) ∧
    (∀ p > -1, p ≠ 0 → IntegrableOn (kernel phi p) (Ioi 0)) ∧
    (∀ p > -1, normalized phi p = Cubic.P p ∧ 0 < normalized phi p) ∧
    endpoint phi = -1 ∧
    (¬ ConcaveOn ℝ (Ioo (-1:ℝ) 0) (fun p => Real.log (normalized phi p))) ∧
    (¬ ConcaveOn ℝ (Ioi (endpoint phi)) (fun p => Real.log (normalized phi p))) := by
  refine ⟨phi_nonneg,phi_integrable,by rw [phi_zero];norm_num,phi_deriv,
    phi_positive,phi_affine,phi_concave,fun _ hp hne => (integrable hp hne).1,
    fun _ hp => ⟨normalized_eq hp,normalized_pos hp⟩,endpoint_eq,
    not_log_concave (Subset.refl _),?_⟩
  rw [endpoint_eq]
  exact not_log_concave (fun _ ht => ht.1)

end Planar.MellinCap
