import JYRadial

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

theorem peak_limit (hf : Law s f) (hn : 0 < n) :
    Tendsto (fun x => radius s f x ^ n) (𝓝[>] 0) (𝓝 (radius s f 0 ^ n)) := by
  have hd := MT.domain s
  obtain ⟨x,hx⟩ := hd.nonempty
  have hp := hx.1
  let c := fun i : ℕ => x/((i:ℝ)+1)
  have ha (i) : 0 < c i := div_pos hp (by positivity)
  have hb (i) : c i ≤ x := div_le_self hp.le (by simp)
  have hc (i) : c i ∈ BP.interval s := hd.lower hx (ha i) (hb i)
  have hm : Antitone c := by intro i j hij; unfold c;gcongr
  have ht : Tendsto c atTop (𝓝 0) :=
    (tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) (g:=fun i : ℕ => (i:ℝ)+1)
      (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).const_div_atTop x
  have h : ∀ᶠ t in 𝓝[>] 0, t ∈ BP.interval s := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)]
      with t ht htx using hd.lower hx ht (le_of_lt htx)
  have hr := MT.law_adm hf hn
  have hi (a b : ℝ) (h₁ : a ∈ BP.interval s) (h₂ : b ∈ BP.interval s) (hab : a ≤ b) :
      radius s f a ^ n ≤ radius s f b ^ n :=
    pow_le_pow_left₀ (hr.nn _ h₁) (hr.mono h₁ h₂ hab) _
  have hl := limit_peak hf hn hc hm ht
  apply tendsto_order.mpr
  constructor
  · intro a h₁
    filter_upwards [h] with t ht'
    exact h₁.trans_le (le_of_tendsto hl ((ht.eventually (gt_mem_nhds ht'.1)).mono
      fun i h' => hi _ _ (hc i) ht' (le_of_lt h')))
  intro b h₂
  obtain ⟨i,h'⟩ := (hl.eventually (gt_mem_nhds h₂)).exists
  filter_upwards [h,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (ha i))] with t ht' he
  exact (hi _ _ ht' (hc i) (le_of_lt he)).trans_lt h'

theorem radius_right (hf : Law s f) (hn : 0 < n) :
    Tendsto (radius s f) (𝓝[>] 0) (𝓝 (radius s f 0)) := by
  have h (x : ℝ) : 0 ≤ radius s f x :=
    Real.rpow_nonneg (mul_nonneg hf.M_eq.1.le measureReal_nonneg) _
  have he := (peak_limit hf hn).rpow_const (p:=(n:ℝ)⁻¹) (Or.inr (by positivity))
  simpa only [Real.pow_rpow_inv_natCast (h _) hn.ne'] using he

end Planar.JY
