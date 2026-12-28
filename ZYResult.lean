import ZYAtoms
import ZYEven
import ZWResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZY
open Dimension NP NJ OP
variable {n : ℕ} {K : Set (Space n)} {F : Dir n → ℝ} {t : ℝ}


/-- A centered, even two-valued trace has a sharp affine fit at intercept -1. -/
theorem binary (hn : 0<n) (hk : PR.Solid K) (hz : 0∈interior K)
    (hf : MemLp F 2 (σ n)) (hm : (∫ ω, power K ω * F ω ∂σ n)=0)
    (ht : 1≤t) (ht' : ∀ᵐ ω ∂σ n, F ω=t ∨ F ω= -1)
    (hK : ∀ y∈K, -y∈K) (hF : ∀ᵐ ω ∂σ n, F (-ω)=F ω) :
    QC.best K F=volume.real K*n ∧ QC.cost K F (-1) 0=volume.real K*n ∧
    (t+1)*QC.cost K F 0 0=2*t*(volume.real K*n) ∧
    (∀ b x, volume.real K*n*(t+1+(t-1)*|(-1:ℝ)-b|)≤(t+1)*QC.cost K F b x) ∧
    ((∃ x, QC.best K F=QC.cost K F 0 x) ↔ t=1) := by
  have ht₀ : 0<t := zero_lt_one.trans_le ht
  have h₁ : 0<t+1 := by positivity
  have hm₁ : 0<volume.real K*n := mul_pos hk.pos (by positivity)
  have ha := two_values hn hk hz hf hm ht ht'
  have hb : QC.cost K F (-1) 0=volume.real K*n := by
    apply mul_left_cancel₀ h₁.ne'
    rw [ha,sub_self,abs_zero,mul_zero,add_zero,sub_neg_eq_add,abs_of_pos h₁,mul_comm]
  have hc : (t+1)*QC.cost K F 0 0=2*t*(volume.real K*n) := by
    rw [ha,sub_zero,sub_zero,abs_of_pos ht₀,abs_neg,abs_one]; ring
  have hlow (b : ℝ) (x : Space n) :
      volume.real K*n*(t+1+(t-1)*|(-1:ℝ)-b|)≤(t+1)*QC.cost K F b x := by
    have hh := mul_le_mul_of_nonneg_left (even_cost hk hz hf hK hF b x) h₁.le
    rw [ha] at hh
    exact (mul_le_mul_of_nonneg_left (scalar ht b) hm₁.le).trans hh
  have hl : ∀ z∈QC.values K F, volume.real K*n ≤ z := by
    rintro _ ⟨b,x,rfl⟩
    apply le_of_mul_le_mul_left _ h₁
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr ht) (abs_nonneg _))) hm₁.le) (hlow b x)
  have hmem : volume.real K*n∈QC.values K F := ⟨-1,0,hb.symm⟩
  have he : QC.best K F=volume.real K*n :=
    le_antisymm (csInf_le ⟨_,hl⟩ hmem) (le_csInf ⟨_,hmem⟩ hl)
  refine ⟨he,hb,hc,hlow,?_⟩
  constructor
  · rintro ⟨x,hx⟩
    have hh := hlow 0 x
    rw [← hx,he,sub_zero,abs_neg,abs_one] at hh
    apply le_antisymm _ ht
    exact le_of_mul_le_mul_left (by linarith only [hh] :
      volume.real K*n*t ≤ volume.real K*n*1) hm₁
  intro h
  refine ⟨0,?_⟩
  rw [he]
  rw [h] at hc
  linarith only [hc]

open Ref ND OR OQ
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {F' : Dir (m+2) → ℝ} {s E : ℝ} {R : ℕ → Trial m} {d l : ℕ → ℝ}

theorem balanced (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F' 2 (σ (m+2))) (hr : Recovery Y 0 2 F' E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hE : 0<E) (he : Tendsto (fun j => Planar.V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E))
    (hm : (∫ ω, power Y ω * F' ω ∂σ (m+2))=0)
    (ht : ∀ᵐ ω ∂σ (m+2), F' ω=1 ∨ F' ω= -1)
    (hK : ∀ y∈Y, -y∈Y) (hF : ∀ᵐ ω ∂σ (m+2), F' (-ω)=F' ω) :
    Tendsto (fun j => FP.dist s (G j)/Real.sqrt (Planar.V.errorV s (G j))) atTop
      (𝓝 ((((m+2:ℕ):ℝ))*XV.rate (m+2) s/Real.sqrt E)) := by
  obtain ⟨hv,_,_,_,hiff⟩ := binary (by omega) hk hz hf hm le_rfl ht hK hF
  have hh := (ZW.sharp hk hz hf hr hd hd' hl hl' hs hG hE he (.inl ⟨hm,hiff.mpr rfl⟩)).1
  rw [hv,mul_div_cancel_left₀ _ hk.pos.ne'] at hh
  exact hh

end Planar.ZY
