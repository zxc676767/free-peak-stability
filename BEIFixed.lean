import BEIBound
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEI
open Dimension NI ND NP NJ ON OQ
variable {m : ℕ} {K A X : Set (Space (m+2))} {M τ t R : ℝ}
  {U V : ℕ → Set (Space (m+2))}

theorem equality (hk : PR.Solid K) (hv : volume.real K=1) (hx : PR.Solid X)
    (hw : volume.real X=1) (hz : BEM.lin K X/((m+2:ℕ):ℝ)=1) :
    ∃ p, NJ.center X p=K := by
  let C := (1/2:ℝ) • (K+X)
  have hc : PR.Solid C := solid_scaled (BBC.sum_solid hk hx) (by norm_num)
  have hb := sum_bound hk hv hx zero_lt_one hz.le
  rw [one_smul,one_mul,one_add_one_eq_two] at hb
  have hm : volume.real C≤volume.real K := by
    rw [hv,show C=(1/2:ℝ) • (K+X) from rfl,smul_volume _ (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq
      (by rw [←mul_pow,show (1/2:ℝ)*2=1 by norm_num,one_pow])
  obtain ⟨p,hp⟩ := BG.equal_volume (by omega : 0<m+2) hk.compact hx.compact hc.compact
    hk.convex hx.convex hc.convex hk.pos (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<1/2) (by norm_num)
    (fun x h y h' => ⟨x+y,Set.add_mem_add h h',smul_add ..⟩) (hv.trans hw.symm) hm
  refine ⟨p,?_⟩
  rw [hp,center_eq,image_image]
  have he : (fun x : Space (m+2) => -p+(x+p))=id := by
    funext x
    simp only [add_comm x p,neg_add_cancel_left,id_eq]
  rw [he,image_id]

theorem first_limit (hk : PR.Solid K) (hx : PR.Solid X)
    (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j))
    (ha : Near K U) (hb : Near X V) :
    Tendsto (fun j => BEM.lin (U j) (V j)/((m+2:ℕ):ℝ)) atTop
      (𝓝 (BEM.lin K X/((m+2:ℕ):ℝ))) := by
  have ht := (path_jet hk hx hu hv ha hb (fun _ => 0) 0 tendsto_const_nhds).2.1
  rw [(BEM.coeff hk hx).1]
  refine ((Tendsto.add ((ha.mass hk hu).const_mul ((m+2:ℕ):ℝ)) ht).div_const _).congr ?_
  intro j
  rw [(BEM.coeff (hu j) (hv j)).1]

end Planar.BEI
