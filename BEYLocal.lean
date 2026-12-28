import BEYBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEY
open Dimension ND NP NJ OP
variable {m : ℕ} {K X Y : Set (Space (m+2))} {p z : Space (m+2)}
  {s I E r : ℝ} {F : Dir (m+2) → ℝ}

variable {R ε : ℝ}

theorem Sample.poly (h : Sample s X Y z r) : ON.Polytope X := by
  obtain ⟨ι,_,l,w,_,_,_,_,hf,_⟩ := h
  refine ⟨ι,inferInstance,l,fun i => w i+l i z,?_⟩
  ext x
  have he : x∈X ↔ x-z∈NJ.center X z := by
    simp [NJ.center,add_sub_cancel]
  rw [he,hf.1]
  exact forall_congr' fun i => by rw [map_sub,sub_le_iff_le_add]

/-- A local upper bound on ratios includes the zero-energy case
automatically, by the exact vanishing of the marked price. -/
theorem local_bound {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {b w : ι → ℝ}
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hx : PR.Solid X) (hz : z∈X) (hy : PR.Solid Y)
    (hf : BCW.Facets (NJ.center X z) l w b)
    (hl : ∀ r, Sample s X Y z r → r≤R) :
    BCQ.value (BCL.bill s l w (fun i => supVal Y (l i)) b) ≤
      2*volume.real X*R*Real.sqrt (OQ.Q X X Y) := by
  rcases (OQ.positive hx hx hy).eq_or_lt with he|he
  · rw [BDP.zero hs hx hz hy hf he.symm,←he,Real.sqrt_zero,mul_zero]
  have hh := hl _ ⟨ι,inferInstance,l,w,b,hx,hz,hy,hf,he,rfl⟩
  rw [div_le_iff₀ (Real.sqrt_pos.mpr he),div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hx.pos)] at hh
  rwa [mul_assoc (2*volume.real X),mul_comm (2*volume.real X)]

/-- Restrict the entire transfer estimate to any fixed neighborhood
of the limiting marked body, rather than optimizing over all bodies. -/
theorem local_price (hs : 0<1+((m+2:ℕ):ℝ)*s) (ht : Tests s I E K p)
    (hR : 0≤R) (hε : 0<ε)
    (hl : ∀ X Y z r, Sample s X Y z r → hausdorffDist K X<ε → dist z p<ε → r≤R) :
    I ≤ 2*R*Real.sqrt E := by
  obtain ⟨A,X,Y,z,D,a,e,J,t,q,hK,hp,hV,he,hg,hj,ht,hq,h⟩ := ht
  let r := fun j => 2*volume.real (X j)*R
  have hr : Tendsto r atTop (𝓝 (2*R)) := by
    simpa only [mul_one] using (hV.const_mul 2).mul_const R
  have he' := he.add (hr.mul he)
  rw [mul_zero,zero_add] at he'
  refine BDZ.transfer (a:=a) (by positivity) (by positivity) hr he' ?_ hj ht hq h
  filter_upwards [hg,Tendsto.eventually_lt_const hε hK,Metric.tendsto_nhds.mp hp ε hε]
    with j hj hx hp'
  obtain ⟨hD,he₀,ha,hX,hz,hY,h₁,h₂,ι,inst,l,b,c,hf,h₃⟩ := hj
  have hr₀ : 0≤r j := by unfold r; positivity
  have hue := mul_nonneg hr₀ he₀
  refine ⟨add_nonneg he₀ hue,h₃.trans ?_,h₁.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hue) (by positivity)))⟩
  have hm := local_bound hs hX hz hY hf (fun r hr => hl _ _ _ r hr hx hp')
  have hb := div_le_div_of_nonneg_right hm hD.le
  rw [mul_div_assoc] at hb
  have hu := hb.trans (mul_le_mul_of_nonneg_left h₂ hr₀)
  exact (add_le_add hu le_rfl).trans_eq (by unfold r; ring)

end Planar.BEY
