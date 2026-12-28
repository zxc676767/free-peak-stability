import OPChain
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure (Space n)}
  {X Y : Ω → Space n} {P : Space n → Dual n} {N k : ℕ}


def atTime (X Y : Ω → Space n) (t : ℝ) (ω : Ω) := line (X ω) (Y ω) t

/-- Bounded compression along the segment. The reference measure ν
may already include a constant multiple of volume. -/
structure Plan (μ : Measure Ω) (ν : Measure (Space n)) (X Y : Ω → Space n) : Prop where
  meas : ∀ t, Measurable (atTime X Y t)
  bound : ∀ t ∈ Icc (0:ℝ) 1, μ.map (atTime X Y t) ≤ ν

def node (X Y : Ω → Space n) (N k : ℕ) := atTime X Y (k/(N:ℝ))

theorem Plan.map_le (h : Plan μ ν X Y) (hN : 0<N) (hk : k≤N) :
    μ.map (node X Y N k) ≤ ν :=
  h.bound _ ⟨by positivity,(div_le_one (by positivity : (0:ℝ)<N)).mpr (by exact_mod_cast hk)⟩

theorem Plan.ae {S : Space n → Prop} (h : Plan μ ν X Y) (hN : 0<N) (hk : k≤N)
    (hs : ∀ᵐ x ∂ν, S x) : ∀ᵐ ω ∂μ, S (node X Y N k ω) :=
  ae_of_ae_map (h.meas _).aemeasurable (ae_mono (h.map_le hN hk) hs)

theorem Plan.node_int (h : Plan μ ν X Y) (hN : 0<N) (hk : k≤N)
    {f : Space n → ℝ} (hi : Integrable f ν) :
    Integrable (fun ω => f (node X Y N k ω)) μ :=
  (hi.mono_measure (h.map_le hN hk)).comp_measurable (h.meas _)

theorem Plan.node_le (h : Plan μ ν X Y) (hN : 0<N) (hk : k≤N)
    {f : Space n → ℝ} (hi : Integrable f ν) (hf : 0 ≤ᵐ[ν] f) :
    (∫ ω, f (node X Y N k ω) ∂μ) ≤ ∫ x, f x ∂ν := by
  unfold node
  rw [← integral_map (h.meas (k/(N:ℝ))).aemeasurable (hi.mono_measure (h.map_le hN hk)).1]
  exact integral_mono_measure (h.map_le hN hk) hf hi

def angular (P : Space n → Dual n) (X Y : Ω → Space n) (ω : Ω) :=
  osc (P (X ω)) (P (Y ω)) (X ω) (Y ω)

def delta (f : Space n → ℝ) (X Y : Ω → Space n) (ω : Ω) := |f (Y ω)-f (X ω)|

theorem Plan.average (h : Plan μ ν X Y) (hN : 0<N) (hp : Pair A B C)
    (hδ : 0<δ) (ha : ∀ᵐ x ∂ν, reach A x ≤ L) (hb : ∀ᵐ x ∂ν, reach B x ≤ L)
    (hs : ∀ᵐ x ∂ν, Touch C x (P x)) (hi : Integrable (loss A B C) ν)
    (hd : Integrable (angular P X Y) μ) :
    (∫ ω, delta (speed A δ P) X Y ω ∂μ) ≤
      ((N:ℝ) * (∫ x, loss A B C x ∂ν) + L*((N:ℝ)⁻¹ * (∫ ω, angular P X Y ω ∂μ)))/δ := by
  let f := fun k ω => loss A B C (node X Y N (k+1) ω)
  have hf (k) (hk : k∈Finset.range N) : Integrable (f k) μ :=
    h.node_int hN (Finset.mem_range.mp hk) hi
  have hh : ∀ᵐ ω ∂μ, ∀ k ≤ N, reach A (node X Y N k ω) ≤ L ∧
      reach B (node X Y N k ω) ≤ L ∧ Touch C (node X Y N k ω) (P (node X Y N k ω)) := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases hk : k≤N
    · exact (h.ae hN hk (ha.and (hb.and hs))).mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ h' => (hk h').elim
  let g := fun ω => ((∑ k ∈ Finset.range N, f k ω) + L*((N:ℝ)⁻¹ * angular P X Y ω))/δ
  have hg : Integrable g μ :=
    ((integrable_finset_sum _ hf).add ((hd.const_mul _).const_mul _)).div_const _
  refine le_trans (b:=∫ ω, g ω ∂μ)
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hg ?_) ?_
  · filter_upwards [hh] with ω hω
    exact chain hp hδ hN (fun k hk => (hω k hk).1) (fun k hk => (hω k hk).2.1)
      (fun k hk => (hω k hk).2.2)
  unfold g
  rw [integral_div,integral_add (integrable_finset_sum _ hf)
    ((hd.const_mul _).const_mul _),integral_const_mul,integral_const_mul,integral_finset_sum _ hf]
  refine div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) hδ.le
  have hh' (k) (hk : k∈Finset.range N) : (∫ ω, f k ω ∂μ) ≤ ∫ x, loss A B C x ∂ν :=
    h.node_le hN (Finset.mem_range.mp hk) hi (hs.mono fun _ hx => loss_pos hp hx)
  simpa [nsmul_eq_mul] using Finset.sum_le_sum hh'

end Planar.OP
