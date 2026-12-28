import NILaw
import NICoeff

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

open ND BP BL Ref
namespace Motion

variable {m : ℕ} (D : Motion (m+2) ι) {P : Polynomial ℝ}

def V₀ := volume.real (cell D.L D.h)

structure Spectrum (P : Polynomial ℝ) : Prop where
  deg : P.natDegree ≤ m+2
  start : P.coeff 0 = D.V₀
  eval : ∀ t>0, P.eval t = volume.real (cell D.L (D.h+t • D.w))

theorem spectrum [Finite ι] {p : Space (m+2)} (hp : ∀ i, D.L i p < D.h i) :
    ∃ P, D.Spectrum P := by
  obtain ⟨P,hd,he,hv⟩ := D.hf.expansion D.hk.compact hp D.hw
  exact ⟨P,hd,he,hv⟩

def X (P : Polynomial ℝ) := first (m+2) D.V₀ P
def Z (P : Polynomial ℝ) := second (m+2) D.V₀ P
def R (P : Polynomial ℝ) := tail D.V₀ P

variable {D}
theorem Spectrum.volume_eq (hP : D.Spectrum P) (ht : 0<t) (hu : 0<u) :
    volume.real (D.body t u) = D.V₀*FG.poly m (D.X P) (D.Z P) (D.R P) t u := by
  rw [body,scaled _ _ _ hu,smul_volume _ hu.le,←hP.eval _ (div_pos ht hu)]
  exact poly_formula hP.deg D.hk.pos hP.start hu t

theorem Spectrum.mass_eq (hP : D.Spectrum P) (hs : 0<1+((m+2:ℕ):ℝ)*s) (ht : 0<t) :
    D.mass s t=D.V₀*FG.series m s (D.X P) (D.Z P) (FG.rest m s (D.R P)) t 0 := by
  rw [mass,← FG.poly_moment hs _ _ _ _ (Nat.zero_le 2),BP.moment,←integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro y hy
  dsimp only [Function.comp_apply]
  rw [hP.volume_eq ht (T_pos s hy),pow_one,pow_zero]
  ring

theorem Spectrum.mass_limit (hP : D.Spectrum P) (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    Tendsto (D.mass s) (𝓝[>] 0) (𝓝 (D.V₀*FG.J (m+2) s 0)) := by
  have h : Continuous (fun t => D.V₀*FG.series m s (D.X P) (D.Z P) (FG.rest m s (D.R P)) t 0) := by
    unfold FG.series FG.rest
    fun_prop
  have h' := h.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  simp only [FG.series,mul_zero,zero_mul,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_pow (by decide : (3:ℕ) ≠ 0)] at h'
  refine h'.congr' ?_
  exact eventually_mem_nhdsWithin.mono fun t ht => (hP.mass_eq hs ht).symm

theorem Spectrum.laws (hP : D.Spectrum P) (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Law s (D.lawFn s t) ∧ M (D.lawFn s t)=1/D.mass s t ∧
      ∀ y≥0, level (D.lawFn s t) y = D.body t (T s y) := by
  filter_upwards [eventually_mem_nhdsWithin,
    (hP.mass_limit hs).eventually (lt_mem_nhds (mul_pos D.hk.pos (FG.J_pos hs)))] with t ht h
  exact D.law (by omega) ht h

theorem Spectrum.variance (hP : D.Spectrum P) (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    Tendsto (fun t => V.errorV s (D.lawFn s t)/t^2) (𝓝[>] 0) (𝓝 ((D.X P)^2-D.Z P)) := by
  apply FG.expansion hs _ _ D.V₀ (D.R P)
  filter_upwards [eventually_mem_nhdsWithin,hP.laws hs] with t ht h
  refine ⟨h.1,?_⟩
  intro y hy
  rw [h.2.2 _ hy.le,hP.volume_eq ht (T_pos s hy)]

end Motion

end Planar.NI
