import Z7PPush
import Z7PCurve
import Z7PPerspective
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7P
open QP
variable {m k : ℕ} {c γ d a u v x y : ℝ}

variable {b : Vec k}

def domain (k : ℕ) := {z : blockType k | z.1 ∈ Ico 0 1 ∧ ∀ i, 0 ≤ z.2 i}

theorem domain_convex (k : ℕ) : Convex ℝ (domain k) := by
  intro x hx y hy u v hu hv huv
  exact ⟨convex_Ico _ _ hx.1 hy.1 hu hv huv, fun i =>
    add_nonneg (mul_nonneg hu (hx.2 i)) (mul_nonneg hv (hy.2 i))⟩

theorem dens_nn (hc : c < 1) (hd : 0 ≤ d)
    (hb : ∀ i, 0 < b i) (z : blockType k) : 0 ≤ dens c γ d b z := by
  by_cases hx : z.1 ∈ Ico (0:ℝ) 1
  · have hp : 0 < stretch γ d z.1 := stretch_pos hd hx.1
    exact mul_nonneg (mul_nonneg (init_nn hc _) (by positivity)) (product_nn hb _)
  simp [dens,init,hx]

theorem dens_pos (hc : c < 1) (hd : 0 ≤ d) (hb : ∀ i, 0 < b i) (z : blockType k) :
    0 < dens c γ d b z ↔ z ∈ domain k := by
  by_cases hx : z.1 ∈ Ico (0:ℝ) 1
  · have hp : 0 < stretch γ d z.1 := stretch_pos hd hx.1
    rw [dens,mul_pos_iff_of_pos_left
      (mul_pos ((init_pos hc _).mpr hx) (inv_pos.mpr (pow_pos hp _)))]
    constructor
    · intro h
      refine ⟨hx,fun i => ?_⟩
      have hh := Finset.prod_ne_zero_iff.mp h.ne' i (Finset.mem_univ i)
      have hh' := (JA.aux_pos (hb i)).mp (lt_of_le_of_ne (JA.aux_nn (hb i) _) hh.symm)
      exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hp)).mp hh'
    · intro hz
      exact Finset.prod_pos fun i _ => (JA.aux_pos (hb i)).mpr
        (mul_nonneg (inv_pos.mpr hp).le (hz.2 i))
  exact iff_of_false (by simp [dens,init,hx]) (fun h => hx h.1)

def E (γ d : ℝ) (b : Vec k) (z : blockType k) :=
  ∑ i, energy (b i) γ (scale d z.1) (z.2 i)
def lgamma (b : Vec k) := ∑ i, Real.log (Real.Gamma (b i+1))

theorem dens_log (hc : c < 1) (hd : 0 ≤ d) (hb : ∀ i, 0 < b i)
    {z : blockType k} (hz : z ∈ domain k) :
    Real.log (dens c γ d b z) = curve (reserve c) (k*γ) d z.1 -
      Real.log (1-c) - E γ d b z - lgamma b := by
  have hp : 0 < stretch γ d z.1 := stretch_pos hd hz.1.1
  have hi := (init_pos hc _).mpr hz.1
  have hq (i : Fin k) : 0 ≤ ((stretch γ d z.1)⁻¹ • z.2) i :=
    mul_nonneg (inv_pos.mpr hp).le (hz.2 i)
  have hw (i : Fin k) (_ : i ∈ Finset.univ) :=
    ((JA.aux_pos (hb i)).mpr (hq i)).ne'
  rw [dens,product,Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hw),
    Real.log_mul hi.ne' (by positivity),init_log hc hz.1,Real.log_inv,Real.log_pow,
    Real.log_prod _ _ hw]
  simp_rw [JA.aux_log (hb _) (hq _)]
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,curve,
    show Real.log (stretch γ d z.1) = γ*Real.log (scale d z.1) from
      Real.log_rpow (scale_pos hd hz.1.1) γ]
  simp only [E,lgamma,energy,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul,stretch]
  ring

theorem shape (hc : c < 1) (hγ : 0 < γ) (hd : 0 ≤ d)
    (hk : (k:ℝ)*γ*d^2 ≤ reserve c)
    (hb : ∀ i, 0 < b i) (hu : ∀ i, b i+γ ≤ 1) :
    ConcaveOn ℝ {z | 0 < dens c γ d b z} (fun z => Real.log (dens c γ d b z)) := by
  rw [show {z | 0 < dens c γ d b z} = domain k from Set.ext fun z => dens_pos hc hd hb z]
  refine ⟨domain_convex _,?_⟩
  intro x hx y hy i j hi hj hij
  dsimp only
  rw [dens_log hc hd hb hx,dens_log hc hd hb hy,dens_log hc hd hb (domain_convex k hx hy hi hj hij)]
  have h := (curve_concave hd (by positivity) hk).2 hx.1 hy.1 hi hj hij
  have hx' := scale_pos hd hx.1.1
  have hy' := scale_pos hd hy.1.1
  have hj' : E γ d b (i • x+j • y) ≤ i*E γ d b x + j*E γ d b y := by
    unfold E
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
      show scale d (i • x+j • y).1 = i*scale d x.1+j*scale d y.1 by
        change 1+d*(i*x.1+j*y.1) = i*(1+d*x.1)+j*(1+d*y.1)
        linarith only [hij]]
    exact Finset.sum_le_sum fun l _ => energy_le (hb l) hγ (hu l) hx' hy' (hx.2 l) (hy.2 l) hi hj hij
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul] at h ⊢
  linarith only [h,hj',congrArg (· * Real.log (1-c)) hij,congrArg (· * lgamma b) hij]
end Planar.Z7P
