import NPContact
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.NP
open Dimension LV NJ
variable {n : ℕ} {A B C K G : Set (Space n)} {X Y : Space n → Space n}
  {w x y z : Space n} {ω : Dir n} {m D R δ M : ℝ} {p : Space n →L[ℝ] ℝ}


def supVal (A : Set (Space n)) (p : Space n →L[ℝ] ℝ) := sSup (p '' A)

theorem sup_cont (ha : IsCompact A) : Continuous (supVal A) :=
  ha.continuous_sSup (f:=fun p : Space n →L[ℝ] ℝ => fun x => p x)
    (continuous_fst.clm_apply continuous_snd)

theorem sup_bound (ha : PR.Solid A) (p : Space n →L[ℝ] ℝ) :
    ∃ x∈A, supVal A p = p x ∧ ∀ y∈A, p y ≤ p x :=
  ha.compact.exists_sSup_image_eq_and_ge ha.nonempty p.continuous.continuousOn

theorem sup_mem (ha : PR.Solid A) (hx : x∈A) (p : Space n →L[ℝ] ℝ) :
    p x ≤ supVal A p := by
  obtain ⟨_,_,he,hm⟩ := sup_bound ha p
  exact (hm x hx).trans_eq he.symm

theorem Tight.exists_mem (h : Tight B C G Y) : ∃ y, y∈G := by
  by_contra! he
  have hz : G = ∅ := by ext x; simp [he x]
  simpa [hz] using h.mass

theorem gap_le (h : Transport A C X Y) (ht : Tight B C G Y)
    (hm : C=JS.mix A B (1/2)) (hs : ∀ u∈C, p u ≤ p x) (hy : y∈G) :
    supVal A p - p (X x) ≤ 2*‖p‖*dist x y := by
  obtain ⟨a,ha,he,_⟩ := sup_bound h.a p
  have he' : (1/2:ℝ) • (a+Y y) ∈ C := by
    rw [hm]
    unfold JS.mix
    rw [smul_add,show (1:ℝ)-1/2=1/2 by norm_num]
    exact Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set (ht.mem y hy))
  have h₁ := hs _ he'
  rw [map_smul,smul_eq_mul,map_add] at h₁
  have h₂ := congrArg p (h.sum x)
  rw [map_add,two_smul,map_add] at h₂
  have h₃ : ‖Y x-Y y‖ ≤ 2*dist x y := by
    simpa only [dist_eq_norm,NNReal.coe_ofNat] using h.ly.dist_le_mul x y
  have h₄ := (le_abs_self _).trans ((p.le_opNorm (Y x-Y y)).trans
    (mul_le_mul_of_nonneg_left h₃ (norm_nonneg p)))
  rw [map_sub] at h₄
  linarith only [he,h₁,h₂,h₄]

theorem contact_max [Nontrivial (Space n)] (hC : PR.Solid C) (hz : z∈interior C)
    (hp : LD.Contact (prof hC hz) ω p) :
    ∀ u∈C, p u ≤ p (z + radius C z ω • ω.1) := by
  intro u hu
  have h₁ : p (u-z) ≤ 1 := hp.1 (u-z) (show z+(u-z)∈C by simpa using hu)
  have h₂ : radius C z ω * p ω.1 = 1 := hp.2
  rw [map_sub] at h₁
  rw [map_add,map_smul,smul_eq_mul,h₂]
  linarith only [h₁]

end Planar.NP
