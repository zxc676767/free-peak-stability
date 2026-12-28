import IGMPeak
import IBFResult
import ICXWeight
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IGM
open Dimension ND NP NJ OP OQ BL HG QC YH IDE
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {s b c : ℝ} {x : Space n} {C D : Set (Dir n)}
variable {p u v : Space n}
open ICW

open IBF KY

theorem no_support {l : Dual n} (hl : l ∈ bodyPolar K) (hp : p∈interior K) (he : l p=1) : False := by
  have ht : Tendsto (fun a : ℝ => a • p) (𝓝[>] (1:ℝ)) (𝓝 p) := by
    simpa only [id_eq,one_smul] using
      ((continuous_id.smul (continuous_const (y:=p))).continuousWithinAt
        (x:=(1:ℝ)) (s:=Ioi 1)).tendsto
  have h₁ : ∀ᶠ a : ℝ in 𝓝[>] 1, 1<a := self_mem_nhdsWithin
  have h₂ : ∀ᶠ a : ℝ in 𝓝[>] 1, a • p ∈ K := ht (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨a,ha,hk⟩ := (h₁.and h₂).exists
  have hu := hl _ hk
  rw [map_smul,smul_eq_mul,he,mul_one] at hu
  exact (not_le.mpr (show 1<a from ha)) hu

theorem no_contact (hn : 1<n) (hk : PR.Solid K) (hz : 0∈interior K)
    (hp : p∈K) (hc : StrictConvex ℝ K) :
    (σ n).restrict (ICW.contact K p) = 0 := by
  have h₀ := zero_cdf hn hk hz hp (isClosed_univ (X:=Dual n)) (left_mem_Icc.mpr zero_le_one)
  rw [preimage_univ,univ_inter,zero_pow (by omega : n-1≠0),ENNReal.ofReal_zero,mul_zero] at h₀
  have h₁ := zero_apply hk hz p univ (IBF.xi K p ⁻¹' Iic 0)
  rw [preimage_univ,univ_inter,h₀] at h₁
  have h₂ : IBF.weight K (IBF.point K ⁻¹' patch K p univ) = 0 := by
    apply measure_mono_null _ h₁.symm
    intro ω hω
    refine ⟨hω,?_⟩
    obtain ⟨hw,l,_,hl,hlp,hlw⟩ := hω
    have he : IBF.point K ω=p := by
      by_contra hne
      have hm := hc hw hp hne (a:=(1/2:ℝ)) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
      apply no_support hl hm
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hlp,hlw]
      norm_num
    change IBF.xi K p ω≤0
    rw [IBF.xi,he,sub_self,gauge_zero]
  have h₃ : ∀ᵐ ω ∂IBF.weight K, IBF.point K ω∉patch K p univ := ae_iff.mpr (by simpa only [not_not] using h₂)
  rw [IBF.weight,ae_withDensity_iff (ICX.radial_cont hk hz).measurable.ennreal_ofReal] at h₃
  apply Measure.restrict_eq_zero.mpr
  apply show (∀ᵐ ω ∂σ n, ω∉ICW.contact K p) → σ n (ICW.contact K p)=0 from
    fun h => by simpa only [not_not,setOf_mem_eq] using ae_iff.mp h
  filter_upwards [h₃,patch_ae hk hz p univ] with ω hw he
  intro hω
  exact hw (ENNReal.ofReal_ne_zero_iff.mpr (ICX.radial_pos hk hz ω)) (he.mpr ⟨mem_univ _,hω⟩)

theorem strict_convex [Nontrivial (Space n)] (h : Motion K S H d F)
    (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hp : p∈K) (hc : StrictConvex ℝ K) :
    YJ.joint s K F = peak s K F p := by
  obtain ⟨b,x,hb⟩ := YJ.attained h hs
  refine (premium h hn hs p).2.mpr ⟨b,x,hb,?_⟩
  simp [no_contact hn h.body h.interior hp hc]
end Planar.IGM