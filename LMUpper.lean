import LMAlign
import LMGap
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LM
open Dimension LI
variable {n : ℕ} {r a b x y t : ℝ}

theorem upper (n : ℕ) : LL.Upper n 1 := by
  intro A B ha ca hb cb va vb _ r hr hs
  let p := volume.real (middle A (r • B))
  let q := volume.real (middle A B)
  have hp : (1+r)/2 ≤ p^(1/((n+1:ℕ):ℝ)) := by
    have hh := bm n ha (hb.smul r) (middle_compact ha (hb.smul r)) ca (cb.smul r)
      (middle_convex ca (cb.smul r)) (by rw [va]; norm_num)
      (by rw [scaled B hr,vb]; positivity)
      (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
      (fun _ hx _ hy => mid_mem hx hy)
    rw [root_scaled B hr,va,vb,Real.one_rpow] at hh
    unfold p
    linarith only [hh]
  have hp' : 0<p := by
    by_contra! hn
    rw [le_antisymm hn (show 0 ≤ p from measureReal_nonneg),Real.zero_rpow (by positivity)] at hp
    linarith only [hp,hr]
  have h1 : p^(1/((n+1:ℕ):ℝ))+(1-r)/2 ≤ q^(1/((n+1:ℕ):ℝ)) :=
    root_bound ha ca hb cb vb hr hs hp'
  have h2 := increment (by positivity) hp (by linarith : 0 ≤ (1-r)/2) (n+1)
  have h3 := pow_le_pow_left₀ (by have := sub_nonneg.mpr hs; positivity) h1 (n+1)
  rw [show (1+r)/2+(1-r)/2=1 by ring,one_pow,one_div,Real.rpow_inv_natCast_pow hp'.le
    (by omega)] at h2
  rw [one_div,Real.rpow_inv_natCast_pow (show 0≤q from measureReal_nonneg) (by omega)] at h3
  change p ≤ ((1+r)/2)^(n+1)+1*(q-1)
  linarith only [h2,h3]

end Planar.LM
