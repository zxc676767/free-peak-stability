import TLEquality

/-! The endpoint and the strict truncations, with exact supports. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TL
open BP ND Dimension MT TS
variable {n : ℕ} {s a b t y m θ : ℝ} {f : Space n → ℝ}
open BL
variable {K : Set (Space n)} {z : Space n}

theorem endpoint_iff (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    ProfileOf f (shape s 0) ↔ UniformBody f := by
  constructor
  · intro hp
    rw [← uniform_iff hf hn hs,(moments hf hn hs hp).1,shape,if_pos rfl,unit_avg]
  rintro ⟨K,_,hv,he⟩ t ht
  have eq : level f t = K := by
    ext x
    change M f * Real.exp (-t) ≤ f x ↔ x ∈ K
    have hh := congrFun he x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx] at hh
      rw [hh]
      exact iff_of_true (mul_le_of_le_one_right hf.M_eq.1.le (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr ht.le))) hx
    rw [indicator_of_not_mem hx] at hh
    rw [hh]
    exact iff_of_false (not_le.mpr (mul_pos hf.M_eq.1 (Real.exp_pos _))) hx
  rw [eq,hv]
  simp [shape,BP.unit_moment]

theorem uniform_attained (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m)
    (he : TS.ratio n s 0 = best n s) (h : PR.Solid K) (hv : m * volume.real K = 1) :
    let g := K.indicator (fun _ => m)
    Law s g ∧ M g = m ∧ 0 < deficit n s g ∧ TD.dist s g = best n s * deficit n s g := by
  obtain ⟨z,hz⟩ := h.nonempty
  let K' := (fun x => -z + x) '' K
  have h' : PR.Solid K' := h.translate _
  have h0 : 0 ∈ K' := ⟨z,hz,neg_add_cancel _⟩
  have hv' : m * volume.real K' * moment n (shape s 0) 0 = 1 := by
    rw [show volume.real K' = volume.real K from PR.vol_translate K (-z),hv]
    simp [shape,BP.unit_moment]
  have eq : shell K' z 1 = K := by
    simp [shell,K',image_image]
  have hh := truncated_attained hn hs hm (mem_insert _ _) he h' h0 hv' z
  rw [truncated,if_pos rfl,eq] at hh
  exact hh

theorem positive_truncation (hm : 0 < m) (h : PR.Solid K) (h0 : 0 ∈ K)
    (ha : a ∈ interval s) (z : Space n) :
    truncated s m a K z = (shell K z a).indicator (TD.gauge s m K z) ∧
    positive (truncated s m a K z) = shell K z a := by
  have he : truncated s m a K z = (shell K z a).indicator (TD.gauge s m K z) := by
    rw [truncated,if_neg ha.1.ne']
  refine ⟨he,?_⟩
  ext x
  change 0 < truncated s m a K z x ↔ x ∈ shell K z a
  constructor
  · intro hx
    by_contra hh
    rw [he,indicator_of_not_mem hh] at hx
    exact lt_irrefl _ hx
  intro hx
  have ht : 0 < BP.time s a := (Ref.T_strict s).lt_iff_lt.mp
    (by rw [BP.T_time ha,Ref.T_zero];exact ha.1)
  apply (mul_pos hm (Real.exp_pos (-(BP.time s a)))).trans_le
  rw [truncated_level hm h h0 (mem_insert_of_mem _ ha) ht,shape,if_neg ha.1.ne',
    BP.low,BP.T_time ha,min_self]
  exact hx

end Planar.TL
