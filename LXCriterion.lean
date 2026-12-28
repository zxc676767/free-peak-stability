import LXQuantile
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane
variable {ι : Type*} {L : Filter ι} {K P J Q D A B : Set (Space 2)}
  {s u v p g k R T t a b c d M : ℝ} {F : ι → Space 2 → ℝ}
  {Z : ι → Space 2} {m : ι → Map₂}

open LB
variable {U W : ℝ → ℝ}

/-- Exact asymptotic equality in a mixed-area test on the common
Hausdorff extraction. The signed velocities are oriented by P. -/
theorem criterion [L.NeBot] (hs : 0<1+2*s) (h : Roots 2 s u v)
    (hF : Tendsto F L (near 2 s)) (hm : ∀ᶠ i in L, MeasurePreserving (m i) volume volume)
    (hk : Body K) (he : Tendsto (fun i => hausdorffDist K (Dlevel s u v F Z m v i)) L (𝓝 0))
    (hu : QData s U W) (ha : Peak U W a) (hun : ∀ b, Peak U W b → b=a)
    (ht : Test K P J U W c) :
    Tendsto (Eval s u v F Z m (fun _ => P)) L (𝓝 (FG.objective U W a)) ↔
      c=a ∧ volume.real P=max 0 (U c^2-W (-c)*U (-c)) ∧
      ∀ Q, Part K Q → Tendsto (fun i => oriented s u v F Z m P i Q)
        L (𝓝 (cross K P Q / FG.objective U W a)) := by
  obtain ⟨hd,hd'⟩ := data (by norm_num;exact hs) h hF hm hk he P
  obtain ⟨hp,hl,hr⟩ := ht.control hs hu hk hd.unit
  have hmax : FG.objective U W c ≤ FG.objective U W a :=
    ha.2.2 (Ioo_subset_Icc_self ht.inside)
  rw [← tendsto_congr' hd',equality hd hp ha.2.1 (hl.trans hmax),ht.mass]
  constructor
  · rintro ⟨hv,hd''⟩
    have hl' := length_sq hk hd.unit ht.left
    rw [ht.mass,hv] at hl'
    have hle : FG.objective U W a ≤ FG.objective U W c :=
      le_trans (le_of_sq_le_sq (by linarith only [hl']) (show 0≤length K P from
        Real.sqrt_nonneg _)) hl
    have hc := hun c ⟨ht.inside,ha.2.1.trans_le hle,
      fun _ hx => (ha.2.2 hx).trans hle⟩
    rw [← hc] at hv
    exact ⟨hc,hv.trans hr,hd''⟩
  rintro ⟨hc,hv,hd''⟩
  rw [hc] at hv hr
  exact ⟨by rw [hc];exact hv.trans hr.symm,hd''⟩

end Planar.LX
