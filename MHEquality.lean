import MHTight
import MHNear
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane LB
variable {K P J : ℕ → Set (Space 2)} {d : ℕ → Set (Space 2) → ℝ}
  {s u v a M : ℝ} {U W : ℝ → ℝ} {c : ℕ → ℝ}
  {f : ℕ → Space 2 → ℝ} {z : ℕ → Space 2}
attribute [local instance] LB.unit_prob

def residual (U W : ℝ → ℝ) (c : ℝ) (P : Set (Space 2)) :=
  volume.real P - max 0 (U c^2-W (-c)*U (-c))

def Saturated (K P : ℕ → Set (Space 2)) (d : ℕ → Set (Space 2) → ℝ)
    (U W : ℝ → ℝ) (c : ℕ → ℝ) (a : ℝ) :=
  Tendsto c atTop (𝓝 a) ∧
  Tendsto (fun i => residual U W (c i) (P i)) atTop (𝓝 0) ∧
  UniformDirection K P d (FG.objective U W a)

theorem Estimates.classify (hh : Estimates K d)
    (hs : 0<1+2*s) (hu : QData s U W)
    (ha : Peak U W a) (hun : ∀ b, Peak U W b → b=a)
    (ht : ∀ᶠ i in atTop, Test (K i) (P i) (J i) U W (c i)) :
    Tendsto (fun i => d i (P i)) atTop (𝓝 (FG.objective U W a)) ↔
    Saturated K P d U W c a := by
  have hp := ht.mono fun _ hi => hi.small hs hu
  have hb := peak_iff hs hu ha hun (ht.mono fun _ hi => hi.inside)
  let L := fun i => length (K i) (P i)
  let m := fun i => FG.objective U W (c i)
  have hl : ∀ᶠ i in atTop, L i ≤ m i := by
    filter_upwards [hh _ zero_lt_one,ht] with i hi ht'
    exact (ht'.control hs hu (body hi.solid) hi.unit).2.1
  have hm : ∀ᶠ i in atTop, m i ≤ FG.objective U W a :=
    ht.mono fun i hi => ha.2.2 (Ioo_subset_Icc_self hi.inside)
  have hq : ∀ᶠ i in atTop, L i ≤ FG.objective U W a :=
    (hl.and hm).mono fun _ hi => hi.1.trans hi.2
  have hr : (fun i => residual U W (c i) (P i)) =ᶠ[atTop] fun i => m i^2 - L i^2 := by
    filter_upwards [hh _ zero_lt_one,ht] with i hi ht'
    obtain ⟨_,_,he⟩ := ht'.control hs hu (body hi.solid) hi.unit
    dsimp only [L,m]
    rw [residual,← he,length_sq (body hi.solid) hi.unit ht'.left,ht'.mass]
    ring
  constructor
  · intro h'
    have hl' := hh.tight hp hq h'
    have hm' : Tendsto m atTop (𝓝 (FG.objective U W a)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' tendsto_const_nhds hl hm
    refine ⟨hb.mp hm',?_,hh.uniform ha.2.1 hp hq h'⟩
    rw [tendsto_congr' hr]
    simpa only [sub_self] using (hm'.pow 2).sub (hl'.pow 2)
  rintro ⟨hc,hres,hdir⟩
  rw [tendsto_congr' hr] at hres
  apply hh.recover ha.2.1 hp _ hdir
  have hm' : Tendsto m atTop (𝓝 (FG.objective U W a)) := hb.mpr hc
  simpa only [sub_zero,sub_sub_cancel,L] using (hm'.pow 2).sub hres

theorem moving_iff (hs : 0<1+2*s) (h : Roots 2 s u v) (hu : QData s U W)
    (ha : Peak U W a) (hun : ∀ b, Peak U W b → b=a)
    (hf : Tendsto f atTop (near 2 s))
    (ht : ∀ᶠ i in atTop, Test (H s u v (f i) (z i) v) (P i) (J i) U W (c i)) :
    Tendsto (fun i => |readout s u v (f i) (z i) (P i)|) atTop (𝓝 (FG.objective U W a)) ↔
      Saturated (fun i => H s u v (f i) (z i) v) P
        (fun i => aligned s u v (f i) (z i) (P i)) U W c a := by
  have hh : Estimates (fun i => H s u v (f i) (z i) v)
      (fun i => aligned s u v (f i) (z i) (P i)) :=
    fun _ he => (hf.eventually (near_estimate hs h he)).mono fun i hi => hi (z i) (P i)
  simpa only [aligned_self] using hh.classify hs hu ha hun ht

end Planar.LX
