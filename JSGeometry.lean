import JSExact
import PRPeakLevel
import VFree

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


/-- Exact common-peak equality on all nonempty sets of allowed positive
peaks. The homothetic description includes the plateau at the peak. -/
theorem exact_geometry (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ b>0, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ d∈Ioo 0 b, V.gap n s d=ε ∧
      (∀ c ∈ Icc 0 b, V.gap n s c≤ε → c≤d) ∧
      ∀ (P : ℝ → Prop) (m : ℝ), 0<m → P m →
        IsGreatest (V.attainable n s ε P) (V.dist n s d) ∧
        V.modulus n s ε P=V.dist n s d ∧
        ∀ f : Space n → ℝ, Law s f → V.errorV s f ≤ ε →
          (TD.dist s f = V.modulus n s ε P ↔
            V.errorV s f=ε ∧ PR.Model (level f) (Ici 0) (BP.high s d)) := by
  obtain ⟨b,hb,hb'⟩ := exact_common hn hs
  refine ⟨b,hb,?_⟩
  filter_upwards [hb'] with ε he
  obtain ⟨d,hd,hg,hl,hf,hP⟩ := he
  refine ⟨d,hd,hg,hl,?_⟩
  intro P m hm hp
  obtain ⟨h₁,h₂⟩ := hP P m hm hp
  refine ⟨h₁,h₂,?_⟩
  intro f h hε
  rw [h₂,(hf _ h hε).2,← PR.upper_geometric_iff h hn hd.1.le]
  exact ⟨fun hv => ⟨by rw [V.errorV,(BL.moments h hn hs hv).2,← V.gap,hg],hv⟩,fun h => h.2⟩

theorem flat_free (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    {A : ℝ} (ha : ((1 / moment n (T s) 0) / ((n:ℝ)+1)) / V.coeff n s < A) :
    ∀ᶠ f in near n s, BL.ProfileOf f (BP.high s (matched s f)) →
       FP.dist s f < A*V.errorV s f := by
  have hl := (V.Free.lost_limit n s).div (V.flat_limit hn hs).2.1 (V.coeff_pos hn hs).ne'
  have ht := tendsto_nhdsWithin_iff.mpr
    (show Tendsto (matched s) (near n s) (𝓝 0) ∧
      ∀ᶠ f in near n s, matched s f ∈ Ioi (0:ℝ) from
       ⟨matched_limit hn hs,(near_matched hn hs one_pos).mono fun _ h => h.1.1⟩)
  filter_upwards [near_data n s,ht.eventually (V.Flat.small_param s),
    ht.eventually (hl.eventually (eventually_lt_nhds ha))] with f hf hc hw
  intro hp
  obtain ⟨g,hg⟩ := V.Free.exists_approx hf.1 hn hs hc hp
  refine lt_of_le_of_lt ((FP.upper hg.law hg.mean).trans (hg.bounds hn hs hc).2) ?_
  rw [Pi.div_apply,div_div_div_cancel_right₀ (pow_pos hc.1 (n+1)).ne'] at hw
  rw [V.errorV,(BL.moments hf.1 hn hs hp).2,← V.gap]
  exact (div_lt_iff₀ (V.gap_pos hn hs hc.1)).mp hw

end Planar.JS
