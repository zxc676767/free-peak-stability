import OWShift
import OTMid
import OVLink
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OW
open Dimension ND NP NJ OQ OR OP
variable {n : ℕ} {K : Set (Space n)} {r R a D x : ℝ}
  {U V L W : ℕ → Set (Space n)} {δ A B : ℕ → ℝ} {F : Dir n → ℝ}

def rad (K : Set (Space n)) (ω : Dir n) := reach K ω.1

theorem rad_cont (h : PR.Solid K) (h₀ : 0∈interior K) :
    Continuous (rad K) :=
  ((continuous_gauge h.convex (mem_interior_iff_mem_nhds.mp h₀)).comp
    continuous_subtype_val).inv₀ fun ω => (gauge_good h h₀ (dir_nz ω)).ne'

theorem rad_data (hn : 0<n) (hk : PR.Solid K) (hz : 0∈interior K)
    (hu : ∀ j, PR.Solid (U j)) (h₁ : ∀ j, volume.real (U j)=1)
    (hU : Near K U) :
    ∀ᶠ j in atTop, Continuous (rad (U j)) ∧
      (∫ w, (rad (U j) w)^n ∂σ n)=(n:ℝ) := by
  filter_upwards [MD.inside hk.compact hk.nonempty hu hU isCompact_singleton
    (singleton_subset_iff.mpr hz)] with j hj
  have h₀ := hj (mem_singleton _)
  exact ⟨rad_cont (hu j) h₀, (power_mass hn (hu j) h₀).2.trans
    (by rw [h₁,one_mul])⟩

theorem unit_gap (hn : 0<n) (h : Aligned K U V L δ F)
    (hw : ∀ j, PR.Solid (W j)) (h₁ : ∀ j, volume.real (W j)=1)
    (hW : Near K W) (hr : 0<r) (hR : 0<R) (ha : 0<a)
    (hα : ∀ j, 0<A j) (hα' : Tendsto A atTop (𝓝 x)) (hx : 0<x) (hD : 0<D)
    (hh : ∀ᶠ j in atTop, a≤A j ∧ A j≤1-a ∧ 1/2≤B j ∧ B j≤1 ∧ 1-B j≤D*δ j^2 ∧
      volume.real (ON.segment (U j) (B j • W j) (A j))≤1)
    (hbound : ∀ᶠ j in atTop, ∀ w, |rad (W j) w| ≤ R)
    (hray : ∀ ε>0, ∀ᶠ j in atTop, ∀ w, r ≤ rad (U j) w ∧ rad (U j) w ≤ R ∧ 0 < rad (V j) w ∧
      |rad (V j) w-rad (U j) w|≤a*r ∧ r ≤ B j*rad (W j) w ∧
      0 ≤ gap (A j) (B j) (rad (U j)) (rad (V j)) (rad (W j)) w ∧
      gap (A j) (B j) (rad (U j)) (rad (V j)) (rad (W j)) w ≤ ε) :
    Aligned K U W (halfway U W) (fun j => δ j/A j) F := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hl (j) : PR.Solid (L j) := by
    rw [h.midpoint,OP.mid,mid_segment]
    exact middle (h.left j) (h.right j)
  have hU : Near K U := h.nearA
  have hV : Near K V := h.nearB
  have hL : Near K L := h.nearC
  have hF : MemLp (rad K) ∞ (σ n) :=
    (rad_cont h.body h.center).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : MemLp (fun w => rad K w * F w) 2 (σ n) := h.square.mul' hF
  have ht := (OV.link h.body h.center h.left h.right hl hU hV hL h.square
    (fun j => 2*δ j)).mp (OV.radial_of_aligned h)
  have hb : Tendsto (fun j => (1-B j)/δ j) atTop (𝓝 0) := by
    have hd := h.scale.const_mul D
    rw [mul_zero] at hd
    refine squeeze_zero' ?_ ?_ hd
    · filter_upwards [hh] with j hj
      exact div_nonneg (sub_nonneg.mpr hj.2.2.2.1) (h.pos j).le
    filter_upwards [hh] with j hj
    rw [div_le_iff₀ (h.pos j),mul_assoc,←sq]
    exact hj.2.2.2.2.1
  have ht' := propagation (c:=(n:ℝ)) (U:=fun j => rad (U j)) (V:=fun j => rad (V j))
    (W:=fun j => rad (W j)) (A:=A) hn hr hR ha h.pos (D:=(n:ℝ)^2*D) (by positivity)
    (by
      filter_upwards [hh,hbound,rad_data hn h.body h.center h.left h.unitA hU,
        rad_data hn h.body h.center h.right h.unitB hV,
        rad_data hn h.body h.center hw h₁ hW] with j hj hr' hu hv hw'
      obtain ⟨hj,hj',hle,_,hh',_⟩ := hj
      refine ⟨hj,by linarith,hu.1,hv.1,hw'.1,hu.2,hv.2,hw'.2,?_,hr'⟩
      have hp := one_add_mul_le_pow (show -2≤B j-1 by linarith) n
      rw [show 1+(B j-1)=B j by ring] at hp
      have h₀ : (0:ℝ) ≤ n := by positivity
      linarith only [mul_le_mul_of_nonneg_left hp h₀,
        mul_le_mul_of_nonneg_left hh' (sq_nonneg (n:ℝ))]) hray hb hf ht
  have hi : (1/2:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hc (j) : PR.Solid (halfway U W j) := stable (h.left j) (hw j) hi
  have hC : Near K (halfway U W) := hU.same hW h.body h.left hw hi
  have hh' := (OV.link h.body h.center h.left hw hc hU hW hC h.square
    (fun j => 2*δ j/A j)).mpr ht'
  have hdone := OV.prepare hn h.body h.center h.unit h.square
    (δ:=fun j => 2*δ j/A j) (fun j => div_pos (mul_pos (by norm_num) (h.pos j)) (hα j))
    (by simpa only [mul_zero,zero_div] using (h.scale.const_mul 2).div hα' hx.ne')
    h.left hw h.unitA h₁ hU hW hh' (D:=OT.midConstant n a * D) (by
      filter_upwards [hh] with j hj
      obtain ⟨hj,hj',hb',hb'',hd',hc'⟩ := hj
      have hm := OT.mid_bound hn (h.left j) (hw j) (h.unitA j) (h₁ j) ha hj hj' hb' hb'' hc'
      rw [mid_segment] at hm
      refine hm.trans ((mul_le_mul_of_nonneg_left hd' (OT.midConstant_pos hn ha).le).trans ?_)
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_pos (OT.midConstant_pos hn ha) hD).le
      apply pow_le_pow_left₀ (h.pos j).le
      rw [le_div_iff₀ (hα j),mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only [hj',ha]) (h.pos j).le)
  simpa only [show (fun j => 2*δ j/A j/2)=(fun j => δ j/A j) by
    funext j;ring] using hdone

end Planar.OW
