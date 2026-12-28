import BDFBand

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDF
open Dimension ND NP BAP BCF BCW
variable {n : ℕ} {d z u v : ℝ} {F K : Set (Space (n+1))}
  {L : Dual (n+1)} {E : NI.Chart n}
variable {ι : Type} [Fintype ι] {l : ι → Dual (n+1)}
  {h m b : ι → ℝ} {i : ι}

omit [Fintype ι] in
theorem cone_eq (hi : h i=0) (l : ι → Dual (n+1)) (b : ι → ℝ) (t : ℝ) :
    cone l h b i t = fan (moving l (h+t • b) i) := by
  simp only [cone,moving,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hi,zero_add]

theorem cone_compact (hk : IsCompact K) (hf : Facets K l h m)
    (hi : h i=0) (b : ι → ℝ) (t : ℝ) : IsCompact (cone l h b i t) := by
  rw [cone_eq hi]
  have hK : K=NI.cell l h := Set.ext hf.1
  obtain ⟨_,_,_,_,ho,_⟩ := hf.2
  rw [hK] at hk
  by_cases ha : (moving l (h+t • b) i).Nonempty
  · exact fan_compact (compact_moving (NI.compact_any hk ho _) i) (convex_moving ..) ha
  rw [not_nonempty_iff_eq_empty.mp ha,fan,insert_empty_eq,convexHull_singleton]
  exact isCompact_singleton

omit [Fintype ι] in
theorem ratio_mem (hi : h i=0) (hb : b i<0) {t : ℝ} (ht : 0<t)
    {x} (hx : x ∈ cone l h b i t) : l i x/(t*b i) ∈ Icc (0:ℝ) 1 := by
  rw [cone_eq hi] at hx
  by_cases ha : (moving l (h+t • b) i).Nonempty
  · have he (x) (hx : x ∈ moving l (h+t • b) i) : l i x=t*b i := by
      simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hi,zero_add] using hx.2
    exact coordinate (convex_moving ..) ha he (mul_neg_of_pos_of_neg ht hb).ne hx
  rw [not_nonempty_iff_eq_empty.mp ha,fan,insert_empty_eq,convexHull_singleton,
    mem_singleton_iff] at hx
  simp [hx]

theorem full_limit (hk : IsCompact K) (hf : Facets K l h m)
    (hi : h i=0) (hb : b i<0) :
    Tendsto (fun t : ℝ => volume.real (cone l h b i t)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (m i * (-b i)/((n+1:ℕ):ℝ))) := by
  have H := band_limit hk hf hi hb zero_le_one
  simp only [max_eq_right zero_le_one,min_self,one_pow,max_self,min_eq_right zero_le_one,
    zero_pow (Nat.succ_ne_zero _),sub_zero,mul_one] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : cone l h b i t ⊆ {x | l i x/(t*b i) ∈ Icc (0:ℝ) 1} :=
    fun _ hx => ratio_mem hi hb ht hx
  rw [inter_eq_left.mpr he]

omit [Fintype ι] in
theorem cut_eq (hi : h i=0) (hb : b i<0) (l : ι → Dual (n+1)) (a : ι → ℝ)
    {t : ℝ} (ht : 0<t) :
    cone l h b i t ∩ {x | l i x/(t*b i) ∈ Icc (a i/b i) (max 1 (a i/b i))} =
    cone l h b i t ∩ {x | l i x ≤ t*a i} := by
  have he : (a i/b i)*(t*b i) = t*a i := by
    rw [mul_left_comm,div_mul_cancel₀ _ hb.ne]
  have hh (x : Space (n+1)) : a i/b i ≤ l i x/(t*b i) ↔ l i x ≤ t*a i := by
    rw [le_div_iff_of_neg (mul_neg_of_pos_of_neg ht hb),he]
  ext x
  exact ⟨fun hx => ⟨hx.1,(hh x).mp hx.2.1⟩,fun hx =>
    ⟨hx.1,(hh x).mpr hx.2,(ratio_mem hi hb ht hx.1).2.trans (le_max_left _ _)⟩⟩

/-- Truncation by an absolute height. This includes a cut beyond either
end of the cone, as well as equality on the base hyperplane. -/
theorem cut_limit (hk : IsCompact K) (hf : Facets K l h m)
    (hi : h i=0) (hb : b i<0) (a : ι → ℝ) :
    Tendsto (fun t : ℝ => volume.real (cone l h b i t ∩ {x | l i x ≤ t*a i})/t)
      (𝓝[>] (0:ℝ)) (𝓝 (m i * (-b i)/((n+1:ℕ):ℝ) *
        (1 - (min 1 (max 0 (a i/b i)))^(n+1)))) := by
  have H := band_limit hk hf hi hb (le_max_right 1 (a i/b i))
  have he : (1:ℝ) ≤ max 0 (max 1 (a i/b i)) := (le_max_left _ _).trans (le_max_right _ _)
  rw [min_eq_left he,one_pow] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [cut_eq hi hb l a ht]

end Planar.BDF
