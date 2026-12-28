import ZZSlice
import ZVFit
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YQ
open Dimension ND Ref HG BL HI
variable {n : ℕ} {s β B c D y : ℝ} {W : ℕ → Set (Space n)}
  {G g : ℕ → Space n → ℝ} {d l b : ℕ → ℝ} {X : ℕ → Space n}
variable {f q : Space n → ℝ} {K : Set (Space n)} {z : Space n}

/-- On an equality law, matching the volumes at two positive heights
already fixes the entire affine profile, including its cutoff and cap. -/
theorem continuation (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hf : Law s f) (hq : Law s q) (hm : BL.mean q = Center.mu n s)
    (hk : PR.Solid K) (hc : 0≤c)
    (he : ∀ t∈({(1:ℝ),2} : Set ℝ), volume.real (slice q (M f) t) =
      (T s t+c)^n*volume.real K) (y : ℝ) :
    volume.real (slice q (M f) y) = (max (T s y+c) 0)^n * volume.real K := by
  obtain ⟨A,L,ha⟩ := ZZ.affine_vol hn hs hf.M_eq.1 hq hm
  let r := volume.real K ^ (1/(n:ℝ))
  have hp : 0<r := Real.rpow_pos_of_pos hk.pos _
  have hr : r^n=volume.real K := by
    unfold r
    rw [one_div,Real.rpow_inv_natCast_pow hk.pos.le hn.ne']
  have h (t : ℝ) (ht : t∈({(1:ℝ),2}:Set ℝ)) (ht' : 0<t) :
      A*T s t+L=(T s t+c)*r := by
    have hu := mul_pos (add_pos_of_pos_of_nonneg (T_pos s ht') hc) hp
    have hv : max (A*T s t+L) 0 = (T s t+c)*r := by
      apply (pow_left_inj₀ (le_max_right _ _) hu.le hn.ne').mp
      rw [←ha,he _ ht,mul_pow,hr]
    have hw := hu.trans_eq hv.symm
    rw [lt_max_iff] at hw
    rwa [max_eq_left (hw.resolve_right (lt_irrefl _)).le] at hv
  have h₁ := h 1 (by simp) one_pos
  have h₂ := h 2 (by simp) (by norm_num)
  have hd : A=r := by
    apply mul_right_cancel₀ (sub_pos.mpr (T_strict s (by norm_num : (1:ℝ)<2))).ne'
    linarith only [h₁,h₂]
  have hl : L=c*r := by rw [hd] at h₁;linarith only [h₁]
  rw [ha,hd,hl,show r*T s y+c*r=(T s y+c)*r by ring,
    ← show 0*r=(0:ℝ) by ring,←max_mul_of_nonneg _ _ hp.le,mul_pow,hr]
  simp

theorem volume_formula (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hf : Law s f) (hq : Law s q) (hm : BL.mean q = Center.mu n s)
    (hk : PR.Solid K) (hc : 0≤c)
    (he : ∀ t>0, slice q (M f) t = shell K z (T s t+c)) (y : ℝ) :
    volume.real (slice q (M f) y) = (max (T s y+c) 0)^n * volume.real K := by
  apply continuation hn hs hf hq hm hk hc _ y
  intro t ht
  have ht' : 0<t := by
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl <;> norm_num
  rw [he _ ht',shell_vol _ _ (add_pos_of_pos_of_nonneg (T_pos s ht') hc).le]

theorem negative_density (hf : Law s f) (hq : Law s q) (hD : 0<D) (hy : y<0) :
    XU.density f q D y = volume.real (slice q (M f) y)/D * Real.exp (-y) := by
  have hp := hf.M_eq.1
  rw [XU.density,HI.gap_slice hp hf hq,JGTV.no_above hf hy,delta_symm,delta_empty]
  field_simp
  ring

end Planar.YQ
