import NNDist

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

variable [Fintype ι] {A : ι → Space (n+2) →L[ℝ] ℝ} {q : Space (n+2)}
  {F : ∀ i, Frame (A i)}

theorem cubic (hk : PR.Solid (cell A h)) (hp : ∀ i, A i q<h i)
    (hi : ∀ i, Facet A h i) (hh : ∀ i, 0≤h i)
    (hm : mean F h d=0) (he : energy F h d=0) :
    Tendsto (fun t : ℝ => |volume.real (cell A (h+t • d))-volume.real (cell A h)|/t^2)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨w,a,z,x,y,Q,f,ha,_,_,_,_,_,hv,_⟩ := NI.result hk hp hh d
  obtain ⟨hx,hy⟩ := identify hk hp hi F ha hv
  have hx' := hx.symm.trans hm
  have hy' : y=0 := by rw [energy,hm,hy] at he;linarith
  let V := volume.real (cell A h)
  have ht : Tendsto (fun t => |V*Q.eval t*t|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Continuous (fun t => |V*Q.eval t*t|) from
      ((continuous_const.mul Q.continuous).mul continuous_id).abs).continuousWithinAt
        (x:=0) (s:=Ioi 0) |>.tendsto
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (one_div_pos.mpr ha))] with t ht₀ hu
  change 0<t at ht₀
  rw [hv _ ht₀ ((lt_div_iff₀ ha).mp hu),hx',hy']
  simp only [mul_zero,zero_mul,add_zero]
  change _ = |V*(1+t^3*Q.eval t)-V|/t^2
  rw [show V*(1+t^3*Q.eval t)-V=(V*Q.eval t*t)*t^2 by ring,abs_mul _ (t^2),abs_of_nonneg (sq_nonneg t),
    mul_div_cancel_right₀ _ (sq_pos_of_pos ht₀).ne']

omit [Fintype ι] in
theorem halfway (A : ι → Space n →L[ℝ] ℝ) (h d : ι → ℝ) (t : ℝ) :
    JS.mix (cell A h) (cell A (h+t • d)) (1/2) ⊆ cell A (h+(t/2) • d) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩ i
  have hr := hy i
  dsimp only
  rw [map_add,map_smul,map_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hr ⊢
  linarith only [hx i,hr]

theorem close (hk : PR.Solid (cell A h)) (hp : ∀ i, A i q<h i)
    (hi : ∀ i, Facet A h i) (hh : ∀ i, 0≤h i)
    (hm : mean F h d=0) (he : energy F h d=0) :
    ∃ w : ℝ → Space (n+2), Tendsto (fun t => HG.delta (BL.shell (cell A h) (w t) 1)
      (cell A (h+t • d))/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := perturb hk.compact hp d
  have hv := cubic hk hp hi hh hm he
  refine NN.translate (by omega) hk (zero_mem hh)
    (fun t => cell A (h+t • d)) (fun t => cell A (h+(t/2) • d)) ?_ ht hv ?_
  · filter_upwards [ht.eventually_const_lt hk.pos] with t hpos
    exact ⟨⟨compact_any hk.compact hp _,NI.convex ..,hpos⟩,compact_any hk.compact hp _,halfway ..⟩
  have h₀ : Tendsto (fun t : ℝ => t/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))).div_const 2
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact half_pos (show 0<t from ht)
  have h₁ := (hv.comp h₀).div_const 4
  rw [zero_div] at h₁
  refine h₁.congr fun t => ?_
  simp only [Function.comp_apply,div_pow,div_div_eq_mul_div]
  ring

end Planar.NN
