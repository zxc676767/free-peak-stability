import TSBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TS
open BP Dimension ND MT
variable {n : ℕ} {s a m x y z C : ℝ} {f : Space n → ℝ}


def deficit (n : ℕ) (s : ℝ) (f : Space n → ℝ) := Center.mu n s - BL.mean f

theorem linear (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    TD.dist s f ≤ best n s * deficit n s f ∧
    (TD.dist s f = best n s * deficit n s f ↔ TF.Equality (interval s) n (weight s)
      (time s) (fun t => radius s f t ^ n) (best n s)) := by
  have he := TF.reduction (model hn hs) (law_adm hf hn)
    (power_rep (domain s) hn (law_adm hf hn)) (TL.mass_eq hf hn) (clip_bound hn hs)
  unfold deficit
  rw [← TL.D_eq hf hn hs,← TL.d_eq hf hn hs]
  exact he

theorem linear_eq (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hd : 0 < deficit n s f) :
    TD.dist s f = best n s * deficit n s f ↔
      ∃ a ∈ insert 0 (interval s), ratio n s a = best n s ∧
        ∃ θ ∈ Ioc (0:ℝ) 1, (n = 1 ∨ θ = 1) ∧ TF.Mix (interval s) n (weight s)
          (fun t => radius s f t^n) a θ := by
  unfold deficit at hd ⊢
  rw [← TL.D_eq hf hn hs,← TL.d_eq hf hn hs]
  rw [← TL.d_eq hf hn hs] at hd
  refine (TF.reduction_pos (model hn hs) (law_adm hf hn)
    (power_rep (domain s) hn (law_adm hf hn)) (TL.mass_eq hf hn) (clip_bound hn hs) hd).trans ?_
  exact exists_congr fun _ => and_congr_right fun ha =>
    and_congr_left' (clip_eq hn hs ha)

theorem attained (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m)
    (ha : a ∈ insert 0 (interval s)) (he : ratio n s a = best n s) :
    ∃ f : Space n → ℝ, Law s f ∧ M f = m ∧ BL.ProfileOf f (TL.shape s a) ∧
      0 < deficit n s f ∧ TD.dist s f = best n s * deficit n s f := by
  obtain ⟨f,hf,hp,hq⟩ := TL.realize hn hs hm ha
  refine ⟨f,hf,hp,(TL.shape_iff hf hn ha).mpr hq,?_⟩
  unfold deficit
  rw [← TL.D_eq hf hn hs,← TL.d_eq hf hn hs,TL.D_congr hq,TL.d_congr hq]
  exact ⟨(model hn hs).d_pos ha,(clip_eq hn hs ha).mpr he⟩

theorem optimal (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m) :
    IsLeast {C : ℝ | ∀ f : Space n → ℝ, Law s f → M f = m →
      TD.dist s f ≤ C * deficit n s f} (best n s) := by
  refine ⟨fun _ hf _ => (linear hf hn hs).1,?_⟩
  intro C hC
  obtain ⟨a,ha,he⟩ := (maximum hn hs).1
  obtain ⟨f,hf,hp,_,hd,hf'⟩ := attained hn hs hm ha he
  exact le_of_mul_le_mul_right (hf'.symm.trans_le (hC f hf hp)) hd

end Planar.TS
