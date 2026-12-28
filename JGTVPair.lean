import JGTVProbe

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

theorem paired (hf : Law s f) (hg : Law s g) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (he : mean g = Center.mu n s)
    (hk : JS.target n s/2 ≤ JS.slopeF s u v f) (hc : 0 ≤ JS.offsetF s u v f)
    (herr : ∀ y ∈ Icc (1:ℝ) 4, |JS.secant s u v f y ^ n-JS.profile s f y ^ n| ≤ r) :
    ∃ z : Space n, ∃ a ∈ Ioo (1:ℝ) 2, ∃ b ∈ Ioo (3:ℝ) 4,
      delta (H s u v f z a) (H s u v f z b) ≤
        4*((2*tv f g)/(floorV n s*Real.exp (-4)))+2*(r/floorV n s) ∧
      |1-volume.real (H s u v f z b)| ≤ r/floorV n s := by
  obtain ⟨z,W,hW,h₀,_,he'⟩ := (TD.gauges hn hs hg.M_eq.1).mp ⟨hg,rfl,he⟩
  obtain ⟨a,ha,A,hA,hd⟩ := probe hf hg hn hs hW h₀ he' hk hc (le_refl 1) (by norm_num)
  obtain ⟨b,hb,B,hB,hd'⟩ := probe hf hg hn hs hW h₀ he' hk hc (by norm_num : (1:ℝ)≤3) le_rfl
  norm_num at ha hb
  have hv (t : ℝ) (ht : t ∈ Icc (1:ℝ) 4) := probe_vol hf hn hs hk hc ht.1 z (herr t ht)
  have hv₁ := hv a ⟨ha.1.le,by linarith only [ha.2]⟩
  have hv₂ := hv b ⟨by linarith only [hb.1],hb.2.le⟩
  have hs' (t : ℝ) (ht : 0<t) : IsCompact (H s u v f z t) :=
    (body_solid hf (scale_pos hf ((half_pos (JS.target_pos hs)).trans_le hk))
      hc z (MT.T_mem s ht)).compact
  exact ⟨z,a,ha,b,hb,nested_estimate (hs' _ (zero_lt_one.trans ha.1))
    (hs' _ (by linarith only [hb.1])) (ray_compact hW hA) (ray_compact hW hB)
    (ray_nested hW h₀ hA hB) hd hd' hv₁ hv₂,hv₂⟩

end Planar.JGTV
