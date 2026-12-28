import MKKernel
import MKDouble

/-! Interior knot count and the finiteness of the full zero set of the dual kernel. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

theorem H_limit (hd : Dom I) (hg : ContinuousOn g I)
    (hi : IntegrableOn (fun t => (1+t)*|g t|) I) :
    Tendsto (H I g) atTop (𝓝 (∫ t in I, g t*t)) := by
  have hm := hd.isOpen.measurableSet
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun a t => g t * min t a) (fun t => (1+t)*|g t|) ?_ ?_ hi ?_
  · exact Eventually.of_forall fun a => (hg.mul ((continuous_id'.min continuous_const).continuousOn)).aestronglyMeasurable hm
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
    filter_upwards [ae_restrict_mem (μ:=volume) hm] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (le_min (hd.pos _ ht).le ha),mul_comm]
    exact mul_le_mul_of_nonneg_right ((min_le_left t a).trans
      (le_add_of_nonneg_left one_pos.le)) (abs_nonneg _)
  · filter_upwards with t
    exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop t] with a ha
      rw [min_eq_left ha])

theorem H_end (hd : Dom I) (hg : ContinuousOn g I)
    (hi : IntegrableOn (fun t => (1+t)*|g t|) I)
    (he : (∫ t in I, g t*t) = 0) : EndZero I (H I g) := by
  refine ⟨by rw [← he]; exact H_limit hd hg hi,fun a ha h => ?_⟩
  rw [← he,H]
  apply setIntegral_congr_fun hd.isOpen.measurableSet
  intro t ht
  dsimp only
  rw [min_eq_left (show t ≤ a from le_of_not_ge fun hh => h (hd.lower ht ha hh))]

theorem kernel_adm (hd : Dom I) (ha : 0 ≤ a) : Adm I (fun t => min t a) := by
  refine ⟨fun t ht => le_min (hd.pos t ht).le ha,
    fun _ _ _ _ h => min_le_min h le_rfl,hd.convex,?_⟩
  intro x _ y _ u v hu hv he
  simp only [smul_eq_mul]
  refine le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hv)) ?_
  calc
    _ ≤ u*a+v*a := by gcongr <;> exact min_le_right _ _
    _ = a := by rw [← add_mul,he,one_mul]

theorem kernel_count (hd : Dom I) (hg : ContinuousOn g I)
    (hi : IntegrableOn (fun t => (1+t)*|g t|) I) (hz : Zeros I g k)
    (hd1 : ∀ S, Adm I S → 0 ≤ ∫ t in I, g t*S t)
    (ha : 0 < α → (∫ t in I, g t) = 0) (hb : 0 < β → (∫ t in I, g t*t) = 0)
    (A : Finset ℝ) (hA : InnerNodes I (H I g) A) :
    2*A.card + (if 0 < α then 1 else 0) + (if 0 < β then 1 else 0) ≤ k := by
  obtain ⟨h₀,h₁⟩ := H_regular hd hg hi
  obtain ⟨D,hD,he⟩ := rolle_twice hd h₀ h₁ (H_origin hd g)
    (fun a ht => hd1 _ (kernel_adm hd (hd.pos a ht).le)) (H₁_end hd hg hi)
    (α:=α) (β:=β) (fun h => (H₁_origin hd g).trans (ha h))
    (fun h => H_end hd hg hi (hb h)) A hA
  rw [← he]
  exact hz D fun x hx => ⟨(hD _ hx).1,neg_eq_zero.mp (hD _ hx).2⟩

theorem kernel_finite (hd : Dom I) (hg : ContinuousOn g I)
    (hi : IntegrableOn (fun t => (1+t)*|g t|) I) (hz : Zeros I g k)
    (hd1 : ∀ S, Adm I S → 0 ≤ ∫ t in I, g t*S t) :
    {a | a ∈ I ∧ H I g a = 0}.Finite := by
  by_contra h
  obtain ⟨A,hA,hc⟩ := Set.Infinite.exists_subset_card_eq h (k+1)
  have he := kernel_count hd hg hi hz hd1 (α:=0) (β:=0) (by simp) (by simp)
    A (fun _ ht => hA ht)
  omega

end Planar.MT

