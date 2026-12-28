import IPAxis
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IP
open Ref YH ICZ IDE
variable {n : ℕ} {s c d r h u v t b e P Q Z : ℝ}

variable {l L m w z : ℝ}

def negAxes (h b : ℝ) (x : Fin n → ℝ) :=
  h * ∑ i, (max (b+x i) 0 + max (b-x i) 0)

def cuts (s h m d L z : ℝ) (Y : ℝ → (Fin n → ℝ) → ℝ) (b : ℝ) (x : Fin n → ℝ) :=
  let t := (∑ i, x i)/L
  let a := d+(b+t)
  let e := d+(b-t)
  let P := h * (∑ i, (max (-(b+x i)) 0 + max (-(b-x i)) 0)) +
    m/2*(max (-a) 0+max (-e) 0)
  IDE.score n s P (negAxes h b x-Y b x + ((m/2-z)*max a 0+m/2*max e 0))
    (Y b x+z*max a 0)

theorem example_packet (hh : 0<h) (hm : 0<m) (hd : 0<d) (hL : 1≤L) (hz : z∈Icc 0 (m/2))
    (Y : ℝ → (Fin n → ℝ) → ℝ) (hY : ∀ b x, Y b x ∈ Icc 0 (negAxes h b x)) (s : ℝ) :
    Packet n s h m d z (cuts s h m d L z Y) := by
  refine ⟨hh,hm,hd,⟨hz.1,hz.2.trans (half_le_self hm.le)⟩,?_,?_⟩
  · have h₀ : Y 0 0=0 := by simpa [negAxes] using hY 0 0
    simp [cuts,negAxes,h₀,max_eq_left hd.le,max_eq_right (neg_nonpos.mpr hd.le)]
    congr 2
    ring
  intro b x
  let t := (∑ i, x i)/L
  let a := d+(b+t)
  let e := d+(b-t)
  have hE := hY b x
  have h₁ := sub_nonneg.mpr hz.2
  have h₂ := (half_pos hm).le
  have hp : 0 ≤ m/2*(max (-a) 0+max (-e) 0) :=
    mul_nonneg h₂ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have hf := diagonal hL b x
  have ha : d-spread b x ≤ max a 0 :=
    le_trans (by unfold a t;linarith only [(abs_le.mp hf.1).1]) (le_max_left a 0)
  have he : d-spread b x ≤ max e 0 :=
    le_trans (by unfold e t;linarith only [(abs_le.mp hf.2).1]) (le_max_left e 0)
  refine ⟨_,negAxes h b x-Y b x,Y b x,(m/2-z)*max a 0+m/2*max e 0,z*max a 0,
    ?_,sub_nonneg.mpr hE.2,hE.1,?_,
    add_nonneg (mul_nonneg h₁ (le_max_right _ _)) (mul_nonneg h₂ (le_max_right _ _)),
    mul_nonneg hz.1 (le_max_right _ _),?_,mul_le_mul_of_nonneg_left ha hz.1,le_rfl⟩
  · exact add_nonneg (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ =>
      add_nonneg (le_max_right _ _) (le_max_right _ _))) hp
  · have hi (y : ℝ) : |y| = max (-y) 0+max y 0 := by
      rcases le_total y 0 with h|h
      · simp [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      · simp [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    have ht : (∑ i, (|b+x i|+|b-x i|)) =
        (∑ i, (max (-(b+x i)) 0+max (-(b-x i)) 0)) +
        ∑ i, (max (b+x i) 0+max (b-x i) 0) := by
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hi,hi];ring
    rw [ht,negAxes]
    unfold a e t at hp
    linarith only [hp]
  · linarith only [mul_le_mul_of_nonneg_left ha h₁,mul_le_mul_of_nonneg_left he h₂]
end Planar.IP