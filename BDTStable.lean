import BDWDefect
import HGHom
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDT
open Dimension NP NI BCW BDW BAP HG BL
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}

/-- Trapping both sets between common walls bounds their difference by the wall layer. -/
theorem trap {A B : Set (Space (n+1))} (hb : IsCompact B)
    (h₁ : A ⊆ U) (h₂ : U ⊆ B) (h₃ : A ⊆ W) (h₄ : W ⊆ B) :
    delta U W ≤ 2 * volume.real (B \ A) := by
  have hf : volume (B \ A) ≠ ∞ :=
    ne_of_lt ((measure_mono diff_subset).trans_lt hb.measure_lt_top)
  rw [delta,two_mul]
  refine add_le_add (measureReal_mono ?_ hf) (measureReal_mono ?_ hf)
  · exact fun _ hx => ⟨h₂ hx.1,fun h => hx.2 (h₃ h)⟩
  exact fun _ hx => ⟨h₄ hx.1,fun h => hx.2 (h₁ h)⟩

/-- A convergent perturbation of the wall speeds has no first-order effect
on the symmetric-difference distance. Only fixed-direction derivatives are used. -/
theorem stable (hk : IsCompact K) (hf : Facets K l h m)
    {B : ℝ → ι → ℝ} (hb : ∀ i, Tendsto (fun d => B d i) (𝓝[>] (0:ℝ)) (𝓝 (b i))) :
    Tendsto (fun d => delta (body l h (B d) d) (body l h b d)/d)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro q hq
    filter_upwards [ht] with d hd
    exact hq.trans_le (div_nonneg (delta_nn ..) hd.le)
  intro q hq
  have hv : Tendsto (fun t => 2*((∑ i,m i*(b i+t))-(∑ i,m i*(b i-t))))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => 2*((∑ i,m i*(b i+t))-(∑ i,m i*(b i-t)))) := by
      fun_prop
    simpa only [sub_zero,add_zero,sub_self,mul_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  obtain ⟨ε,hε,he⟩ := (ht.and (hv.eventually_lt_const hq)).exists
  let L := fun i => b i-ε
  let R := fun i => b i+ε
  have hl (i) : L i < b i := sub_lt_self _ hε
  have hr (i) : b i < R i := lt_add_of_pos_right _ hε
  have hD := BDW.subtract (BDW.first hk hf R) (BDW.first hk hf L) (by
    filter_upwards [ht] with d hd
    exact ⟨BDW.compact hk hf R d,BDW.compact hk hf L d,
      enlarge (fun i => ((hl i).trans (hr i)).le) hd.le⟩)
  have hm : ∀ᶠ d in 𝓝[>] (0:ℝ),∀ i,L i < B d i ∧ B d i < R i :=
    eventually_all.mpr fun i =>
      ((hb i).eventually_const_lt (hl i)).and ((hb i).eventually_lt_const (hr i))
  filter_upwards [ht,hm,(hD.const_mul 2).eventually_lt_const he] with d hd hh hq'
  apply lt_of_le_of_lt _ hq'
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (trap (BDW.compact hk hf R d) (enlarge (fun i => (hh i).1.le) hd.le)
      (enlarge (fun i => (hh i).2.le) hd.le) (enlarge (fun i => (hl i).le) hd.le)
      (enlarge (fun i => (hr i).le) hd.le)) hd.le

end Planar.BDT
