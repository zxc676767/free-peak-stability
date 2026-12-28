import NNInterior

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

variable {A : ι → Space (n+1+1) →L[ℝ] ℝ}

theorem no_triple (hi : ∀ i, Facet A h i) {i j k : ι} (hj : j≠i) (hk : k≠i) (hk' : k≠j)
    (a b : ℝ) (he : ∀ x, h k-A k x=(h i-A i x)*a+(h j-A j x)*b) : False := by
  obtain ⟨x,hx,hx'⟩ := hi i
  obtain ⟨y,hy,hy'⟩ := hi j
  obtain ⟨z,hz,hz'⟩ := hi k
  have hp := he x
  have hq := he y
  have hr := he z
  rw [hx,sub_self,zero_mul,zero_add] at hp
  rw [hy,sub_self,zero_mul,add_zero] at hq
  have hb := pos_of_mul_pos_right (hp ▸ sub_pos.mpr (hx' k hk)) (sub_pos.mpr (hx' j hj)).le
  have ha := pos_of_mul_pos_right (hq ▸ sub_pos.mpr (hy' k hk')) (sub_pos.mpr (hy' i hj.symm)).le
  have hs := add_pos (mul_pos (sub_pos.mpr (hz' i hk.symm)) ha)
    (mul_pos (sub_pos.mpr (hz' j hk'.symm)) hb)
  rw [←hr,hz,sub_self] at hs
  exact (lt_irrefl _ hs)

theorem ridge_proper (hi : ∀ i, Facet A h i) (F : Frame (A i))
    {j : {j // j≠i}} (G : Frame (F.rows j)) :
    Proper G.rows (G.ht (F.ht h)) := by
  intro k
  by_contra! he
  refine no_triple hi j.2 k.val.2 (fun hx => k.2 (Subtype.ext hx))
    (F.coef k.val - F.coef j*G.coef k.val) (G.coef k.val) ?_
  intro x
  have ha := G.slack (F.ht h) k (F.e x).2
  rw [he,sub_self,F.slack,F.slack] at ha
  linarith only [ha]

end Planar.NN
