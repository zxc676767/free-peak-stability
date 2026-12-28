import JDSequence
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every nonempty compact set has a continuous maximum of its family
of linear functionals. Compact convex sets therefore furnish exactly
the support functions used in the tests. -/
theorem maximum_continuous {K : Set (E →L[ℝ] ℝ)} (hk : IsCompact K) (hn : K.Nonempty) :
    ∃ f : C(E,ℝ), ∀ x, (∃ z ∈ K, z x = f x) ∧ ∀ z ∈ K, z x ≤ f x := by
  choose z hz hm using fun x : E => hk.exists_isMaxOn hn
    ((ContinuousLinearMap.apply ℝ ℝ x).continuous.continuousOn)
  let f := fun x => z x x
  have h (x : E) (w) (hw : w ∈ K) : w x ≤ f x := hm x hw
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let T := R.toNNReal
  have hle (x y : E) : f x - f y ≤ (T:ℝ)*‖x-y‖ := by
    calc
      _ ≤ z x x - z x y := sub_le_sub_left (h y _ (hz x)) _
      _ = z x (x-y) := (map_sub (z x) _ _).symm
      _ ≤ ‖z x (x-y)‖ := le_abs_self _
      _ ≤ ‖z x‖*‖x-y‖ := (z x).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((hR _ (hz x)).trans (Real.le_coe_toNNReal R)) (norm_nonneg _)
  have hl : LipschitzWith T f := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [Real.norm_eq_abs]
    exact abs_le'.mpr ⟨hle x y,by rw [neg_sub, norm_sub_rev]; exact hle y x⟩
  exact ⟨⟨f,hl.continuous⟩,fun x => ⟨⟨z x,hz x,rfl⟩,h x⟩⟩

def FiniteMax (D : Set (E →L[ℝ] ℝ)) (f : C(E,ℝ)) :=
  ∃ K : Set (E →L[ℝ] ℝ), K.Finite ∧ K ⊆ D ∧
    ∀ x, (∃ z ∈ K, z x = f x) ∧ ∀ z ∈ K, z x ≤ f x

theorem FiniteMax.support {D : Set (E →L[ℝ] ℝ)} {f : C(E,ℝ)}
    (hf : FiniteMax D f) : Support f := by
  obtain ⟨K,hK,_,h⟩ := hf
  refine ⟨convexHull ℝ K,hK.isCompact_convexHull,convex_convexHull _ _,fun x => ?_⟩
  obtain ⟨z,hz,hz'⟩ := (h x).1
  refine ⟨⟨z,subset_convexHull ℝ _ hz,hz'⟩,?_⟩
  have hc : Convex ℝ {w : E →L[ℝ] ℝ | w x ≤ f x} :=
    convex_halfSpace_le (ContinuousLinearMap.apply ℝ ℝ x).toLinearMap.isLinear _
  exact fun w hw => convexHull_min (fun z h' => (h x).2 z h') hc hw

theorem finite_approx {D : Set (E →L[ℝ] ℝ)} (hd : Dense D)
    {f : C(E,ℝ)} (hf : Support f) {T : Set E} (ht : IsCompact T)
    (hn : T.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ g, FiniteMax D g ∧ ∀ x ∈ T, |f x-g x| ≤ ε := by
  obtain ⟨K,_,_,hk⟩ := hf
  obtain ⟨R,hR⟩ := ht.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let B := |R|+1
  have hb : 0 < B := by unfold B; positivity
  have aux (x : E) : ∃ w ∈ D, ∃ z ∈ K, z x = f x ∧ ∀ y ∈ T, |z y-w y| < ε := by
    obtain ⟨z,hz,hzx⟩ := (hk x).1
    obtain ⟨w,hw,hwz⟩ := hd.exists_dist_lt z (div_pos he hb)
    refine ⟨w,hw,z,hz,hzx,fun y hy => ?_⟩
    rw [dist_eq_norm] at hwz
    have hy' : ‖y‖ ≤ B := (hR y hy).trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
    exact ((z-w).le_opNorm y).trans_lt
      ((mul_le_mul_of_nonneg_left hy' (norm_nonneg _)).trans_lt ((lt_div_iff₀ hb).mp hwz))
  choose w hw h using aux
  let U := fun x => {y | f y - w x y < ε}
  have hu (x) : IsOpen (U x) := isOpen_lt (f.continuous.sub (w x).continuous) continuous_const
  have hsub : T ⊆ ⋃ x, U x := by
    intro x hx
    obtain ⟨z,_,hz,hz'⟩ := h x
    exact mem_iUnion.mpr ⟨x,by
      change f x-w x x < ε
      rw [← hz]
      exact (abs_lt.mp (hz' x hx)).2⟩
  obtain ⟨s,hs⟩ := ht.elim_finite_subcover U hu hsub
  let W := w '' (s : Set E)
  have hs' (y) (hy : y ∈ T) : ∃ v ∈ W, f y-v y < ε := by
    obtain ⟨x,hx,h'⟩ := mem_iUnion₂.mp (hs hy)
    exact ⟨w x,⟨x,hx,rfl⟩,h'⟩
  obtain ⟨y,hy⟩ := hn
  obtain ⟨v,hv,_⟩ := hs' y hy
  have hw' : W.Finite := s.finite_toSet.image w
  obtain ⟨g,hg⟩ := maximum_continuous hw'.isCompact ⟨v,hv⟩
  refine ⟨g,⟨W,hw',?_,hg⟩,fun x hx => ?_⟩
  · rintro _ ⟨a,_,rfl⟩
    exact hw a
  · obtain ⟨v',hv',hv''⟩ := hs' x hx
    obtain ⟨_,⟨a,_,rfl⟩,ha⟩ := (hg x).1
    obtain ⟨z,hz,_,hz'⟩ := h a
    exact abs_le.mpr ⟨by linarith [(hk x).2 z hz,(abs_lt.mp (hz' x hx)).1],
      by linarith [(hg x).2 _ hv']⟩

end Planar.JD

