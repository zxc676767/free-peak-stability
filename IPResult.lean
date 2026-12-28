import IPAxis
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IP
open Ref YH ICZ IDE
variable {n : ℕ} {s c d r h u v t b e P Q Z : ℝ}

variable {l L m w z : ℝ}

variable {f : ℝ → (Fin n → ℝ) → ℝ}

theorem deficit (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : Bounds n s l L)
    (hf : Packet n s h m d z f) (b : ℝ) (x : Fin n → ℝ) :
    f 0 0 + (h*l-m*L)*spread b x ≤ f b x := by
  have hm := sub_nonneg.mpr hf.mark.2
  have hz := hf.mark.1
  have hw : 0≤spread b x := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨c,hi,he,h₁,h₂,h₃,h₄,h₅⟩ := hc.2.2 0 _ _ le_rfl
    (mul_nonneg hm hf.drop.le) (mul_nonneg hz hf.drop.le)
  obtain ⟨P,Q,Z,u,v,hP,hQ,hZ,hA,hu,hv,hu',hv',hB⟩ := hf.split b x
  have hh := (mul_le_mul_of_nonneg_left (axes hn b x) hf.pos.le).trans hA
  rw [hf.origin,he]
  refine le_trans ?_ ((le_score hn hs hP (add_nonneg hQ hu) (add_nonneg hZ hv) hi).trans hB)
  unfold payoff
  linarith only [mul_le_mul_of_nonneg_right hh hc.1.le,
    mul_le_mul_of_nonneg_left h₁ hP, mul_le_mul_of_nonneg_left h₂ hQ,
    mul_le_mul_of_nonneg_left h₃ hZ,
    mul_le_mul_of_nonneg_right hu' (hc.1.le.trans h₂),
    mul_le_mul_of_nonneg_right hv' (hc.1.le.trans h₃),
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg hm hw),
    mul_le_mul_of_nonneg_left h₅ (mul_nonneg hz hw)]

theorem unique_fit (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : Bounds n s l L)
    (hf : Packet n s h m d z f) (hg : m*L<h*l) (b : ℝ) (x : Fin n → ℝ) :
    f 0 0 ≤ f b x ∧ (f b x=f 0 0 ↔ b=0 ∧ x=0) := by
  have hw : 0≤spread b x := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rcases hw.eq_or_lt with he|he
  · obtain ⟨rfl,rfl⟩ := locked.mp he.symm
    simp
  · have hh := (lt_add_of_pos_right (f 0 0) (mul_pos (sub_pos.mpr hg) he)).trans_le
      (deficit hn hs hc hf b x)
    exact ⟨hh.le,iff_of_false hh.ne' (fun h => he.ne' (locked.mpr h))⟩

theorem strict_price (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    {g : ℝ → (Fin n → ℝ) → ℝ} (hf : Packet n s h m d z f)
    (hg : Packet n s h m d w g) (he : z<w) : f 0 0 < g 0 0 := by
  rw [hf.origin,hg.origin]
  exact gap hn hs le_rfl (mul_nonneg (sub_nonneg.mpr hf.mark.2) hf.drop.le)
    (mul_nonneg hf.mark.1 hf.drop.le) (mul_nonneg (sub_nonneg.mpr hg.mark.2) hg.drop.le)
    (mul_nonneg hg.mark.1 hg.drop.le) (by ring) (mul_lt_mul_of_pos_right he hf.drop)
end Planar.IP