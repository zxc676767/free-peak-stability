import LOBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical RealInnerProductSpace
namespace Planar.LO
open Dimension
variable {n : ℕ} {A B : Set (Space n)} {f g : Space n → ℝ}
  {x y z p q : Space n} {a b t : ℝ}
variable {u v : Space n} {X Y : Space n → Space n}


theorem Supports.mono (h : Supports A f x y) (k : Supports A f u v) :
    0 ≤ ⟪x-u,y-v⟫ := by
  have h₁ := h.2 _ k.1
  have h₂ := k.2 _ h.1
  simp only [inner_sub_left,inner_sub_right] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem norm_mono (h : 0 ≤ ⟪u,v⟫) : ‖u‖ ≤ ‖u+v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right]
  rw [real_inner_comm v u]
  linarith only [h, real_inner_comm v u, real_inner_self_nonneg (x:=v)]

theorem Supports.unique (h : Supports A f x y) (k : Supports A f u v)
    (hs : x+y=u+v) : x=u := by
  have h0 := norm_mono (h.mono k)
  rw [show x-u+(y-v) = x+y-(u+v) by abel,hs,sub_self,norm_zero] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

structure Graph (A : Set (Space n)) (f : Space n → ℝ) (X Y : Space n → Space n) : Prop where
  supp : ∀ p, Supports A f (X p) (Y p)
  eq : ∀ p, X p + Y p = (2:ℝ) • p

theorem graph_exists (ha : IsCompact A) (ne : A.Nonempty)
    (hf : ConvexOn ℝ A f) (hc : Continuous f) :
    ∃ X Y, Graph A f X Y := by
  choose X hX using exists_point ha ne hf hc
  exact ⟨X,fun p => (2:ℝ) • p-X p,hX,by intro;dsimp;abel⟩

theorem Graph.dist (h : Graph A f X Y) (p q : Space n) :
    ‖X p-X q‖ ≤ 2*‖p-q‖ ∧ ‖Y p-Y q‖ ≤ 2*‖p-q‖ := by
  have h0 := (h.supp p).mono (h.supp q)
  have he : X p-X q+(Y p-Y q) = (2:ℝ) • (p-q) := by
    rw [smul_sub,← h.eq,← h.eq]; abel
  have h1 := norm_mono h0
  rw [real_inner_comm] at h0
  have h2 := norm_mono h0
  rw [add_comm] at h2
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)] at h1 h2
  exact ⟨h1,h2⟩

theorem Graph.lip (h : Graph A f X Y) : LipschitzWith 2 X ∧ LipschitzWith 2 Y := by
  constructor <;> apply LipschitzWith.of_dist_le_mul <;> intro p q <;>
    simp only [dist_eq_norm_sub,NNReal.coe_ofNat]
  · exact (h.dist p q).1
  · exact (h.dist p q).2

end Planar.LO
