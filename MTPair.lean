import MTRange

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}

variable {m : ℕ → ℝ} {T : ℝ → ℝ}

structure Bounds (I : Set ℝ) (A : Set (ℝ → ℝ)) (F : (ℝ → ℝ) → ℝ)
    (S T : ℝ → ℝ) : Prop where
  left : S ∈ A
  right : T ∈ A
  range_eq : F '' A = Icc (F S) (F T)
  left_eq : ∀ R ∈ A, F R = F S ↔ EqOn R S I
  right_eq : ∀ R ∈ A, F R = F T ↔ EqOn R T I

def Ends (I : Set ℝ) (A : Set (ℝ → ℝ)) (F : (ℝ → ℝ) → ℝ)
    (S T : ℝ → ℝ) := Bounds I A F S T ∨ Bounds I A F T S

theorem pair_bounds (h : System I n w η k) (hk : 0 < k) (hm : m 0 = 1)
    (hS : S ∈ fiber I n w η k m) (hT : T ∈ fiber I n w η k m)
    (hs : ∃ j b, Spline I S j b ∧ j ≤ k) (ht : ∃ j b, Spline I T j b ∧ j ≤ k)
    (hlt : mom I n w (η k) S < mom I n w (η k) T) :
    Bounds I (fiber I n w η k m) (mom I n w (η k)) S T := by
  have hl := ((extremal_iff h hk hm hS).mpr hs).resolve_right
    (fun e => not_le.mpr hlt (e.2 ⟨T,hT,rfl⟩))
  have hu := ((extremal_iff h hk hm hT).mpr ht).resolve_left
    (fun e => not_le.mpr hlt (e.2 ⟨S,hS,rfl⟩))
  obtain ⟨_,_,hs',hs''⟩ := hs
  obtain ⟨_,_,ht',ht''⟩ := ht
  exact ⟨hS,hT,moment_range h hk hm hl hu,fun _ hr => spline_unique h hS hs' hs'' hr,
    fun _ hr => spline_unique h hT ht' ht'' hr⟩

theorem completion {η' : ℕ → ℝ → ℝ} (h' : System I n w η' k)
    (hk : 0 < k) (hm : m 0 = 1) (he : ∀ i < k, η' i = η i)
    (hS : S ∈ fiber I n w η k m) (hT : T ∈ fiber I n w η k m)
    (hs : ∃ j b, Spline I S j b ∧ j ≤ k) (ht : ∃ j b, Spline I T j b ∧ j ≤ k)
    (hne : ¬ EqOn S T I) :
    Ends I (fiber I n w η k m) (mom I n w (η' k)) S T := by
  have heq : fiber I n w η k m = fiber I n w η' k m := by
    ext R
    change (Adm I R ∧ _) ↔ (Adm I R ∧ _)
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [he i hi]
  rw [heq] at hS hT ⊢
  have ⟨_,_,ht',hj⟩ := ht
  rcases lt_or_gt_of_ne (mt (spline_unique h' hT ht' hj hS).mp hne) with l|l
  · exact Or.inl (pair_bounds h' hk hm hS hT hs ht l)
  exact Or.inr (pair_bounds h' hk hm hT hS ht hs l)

end Planar.MT
