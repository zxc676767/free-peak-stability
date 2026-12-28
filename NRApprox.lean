import NRCountable
import NRBounded

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NR
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}

variable {α β : Form n → ℝ} {K : ℝ → Set (Space n)}

theorem outer_flow (h : Flow K) (he : Represent K α β) (hb : ∀ L, 0≤β L)
    (D : ℕ → Form n) (j : ℕ) : Flow (outer α β D j) := by
  have hsub (t) : K t ⊆ outer α β D j t :=
    fun p hp L _ => (he t p).mp hp L
  refine ⟨outer_compact α β D j,?_,?_,?_,h.start.mono (hsub _),?_⟩
  · intro x y hxy p hp L hL
    exact (hp L hL).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (hb L)))
  · intro p
    have eq : {t|p∈outer α β D j t} = ⋂ L∈grid D j, {t|L p ≤ α L + β L*t} := by
      ext t
      simp only [outer,mem_setOf_eq,mem_iInter]
    rw [eq]
    exact isClosed_biInter fun L _ =>
      isClosed_le continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  · intro x y a b p q hp hq ha hb' he L hL
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (hp _ hL) ha,
      mul_le_mul_of_nonneg_left (hq _ hL) hb',congrArg (fun z => z*α L) he]
  obtain ⟨r,hr,hv⟩ := h.full
  exact ⟨r,hr,hv.trans_le (measureReal_mono (hsub _) (outer_compact ..).measure_lt_top.ne)⟩

theorem outer_approx (h : Flow K) (he : Represent K α β) (hb : ∀ L, 0≤β L) :
    ∃ G : ℕ → ℝ → Set (Space n), (∀ j, Flow (G j) ∧ Planes (G j)) ∧
      (∀ t, Antitone (fun j => G j t)) ∧ ∀ t, (⋂ j, G j t) = K t := by
  obtain ⟨D,hD⟩ := he.countable
  refine ⟨outer α β D,fun j => ⟨outer_flow h he hb D j,outer_planes hb α D j⟩,
    outer_anti α β D,?_⟩
  intro t
  ext p
  rw [mem_iInter]
  constructor
  · intro hp
    refine (hD t p).mpr fun i => hp (i+1) (D i) ?_
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self _),rfl⟩)
  exact fun hp _ L _ => (he t p).mp hp L

/-- One decreasing sequence of finite affine systems works at every
real section parameter, including the peak and all extrapolated levels. -/
theorem approx (hu : 0<u) (hv : u<v) (hp : NL.Pair s u v A B) :
    ∃ K : ℕ → ℝ → Set (Space n), (∀ j, NL.Flow (K j) ∧ Planes (K j)) ∧
      (∀ t, Antitone (fun j => K j t)) ∧ ∀ t, (⋂ j, K j t) = NL.sectionAt s u v A B t := by
  obtain ⟨α,β,hb,he⟩ := section_rep hv hp
  exact outer_approx (section_flow hu hv hp.first hp.last hp.nested hp.start) he hb

end Planar.NR
