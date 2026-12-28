import NPGap
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.NP
open Dimension LV NJ
variable {n : ℕ} {A B C K G : Set (Space n)} {X Y : Space n → Space n}
  {w x y z : Space n} {ω : Dir n} {m D R δ M : ℝ} {p : Space n →L[ℝ] ℝ}


def bad (C G : Set (Space n)) := (C \ G).indicator (fun _ => (1:ℝ))

theorem Tight.bad_int (ht : Tight B C G Y) (hc : PR.Solid C) :
    Integrable (bad C G) ∧ (∫ x, bad C G x) ≤ volume.real C - 1 := by
  have hd := hc.compact.measurableSet.diff ht.meas
  have hf : volume C ≠ ∞ := hc.compact.measure_lt_top.ne
  have hi : IntegrableOn (fun _ => (1:ℝ)) C := integrableOn_const.mpr (Or.inr (lt_top_iff_ne_top.mpr hf))
  refine ⟨(hi.mono_set diff_subset).integrable_indicator hd,?_⟩
  rw [bad,integral_indicator hd,setIntegral_const,smul_eq_mul,mul_one,measureReal_diff ht.sub ht.meas hf]
  apply sub_le_sub_left
  simpa using ENNReal.toReal_mono (measure_ne_top_of_subset ht.sub hf) ht.mass

def mulGap (M R m : ℝ) := 2*M+4*M*R/m

theorem coef_pos (hM : 0<M) (hR : 0<R) (hm : 0<m) : 0 < mulGap M R m := by
  unfold mulGap
  positivity

theorem gap_ray (h : Transport A C X Y) (ht : Tight B C G Y)
    (hmix : C=JS.mix A B (1/2)) (hR : 0<R) (hc : C ⊆ closedBall 0 R)
    (hM : 0<M) (hp : ‖p‖ ≤ M) (hm : 0<m)
    (hz : z∈interior C) (hr : 2*m ≤ radius C z ω)
    (hs : ∀ u∈C, p u ≤ p (z + radius C z ω • ω.1))
    (hi : IntegrableOn (along z (bad C G) ω) (Ioi (0:ℝ))) :
    supVal A p - p (X (z + radius C z ω • ω.1)) ≤
      mulGap M R m * (coeff n m * rad z (bad C G) ω) := by
  let r := radius C z ω
  let x := z + r • ω.1
  let q := supVal A p - p (X x)
  let T := mulGap M R m
  have ht' := coef_pos hM hR hm
  have hv (y) (hy : y∈G) : q ≤ 2*M*dist x y :=
    (gap_le h ht hmix hs hy).trans (mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_left hp (by norm_num)) dist_nonneg)
  have hu : q/T ≤ m := by
    obtain ⟨y,hy⟩ := ht.exists_mem
    have hx : x ∈ C := ray_mem h.c hz ω r ⟨radius_pos h.c hz _,le_rfl⟩
    have hd := (dist_triangle_right x y 0).trans (add_le_add
      (mem_closedBall.mp (hc hx)) (mem_closedBall.mp (hc (ht.sub hy))))
    apply (div_le_iff₀ ht').mpr
    refine (hv y hy).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_)
    rw [mulGap,mul_add m,mul_div_cancel₀ _ hm.ne']
    nlinarith only [mul_pos hm hM]
  have ha : m ≤ r-q/T := by unfold r;linarith only [hr,hu]
  have hd : 2*M ≤ T := le_add_of_nonneg_right (by positivity)
  have hb (t) (ht₁ : t∈Ioc (r-q/T) r) : 1 = bad C G (z+t • ω.1) := by
    refine (indicator_of_mem (s:=C \ G) ⟨ray_mem h.c hz ω t
      ⟨(hm.trans_le ha).trans ht₁.1,ht₁.2⟩,?_⟩ (fun _ => (1:ℝ))).symm
    intro hh
    have he : dist x (z+t • ω.1) = r-t := by
      rw [dist_eq_norm,show x=z+r • ω.1 from rfl,add_sub_add_left_eq_sub,← sub_smul,
        norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht₁.2),norm_eq_of_mem_sphere ω,mul_one]
    have hl := (hv _ hh).trans (mul_le_mul_of_nonneg_right hd dist_nonneg)
    rw [he,mul_comm,← div_le_iff₀ ht'] at hl
    linarith only [hl,ht₁.1]
  have he := along_bound hm ha hi (fun x => indicator_nonneg
    (fun _ _ => zero_le_one) x) (fun _ => zero_le_one) hb
  rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc] at he
  have he' : q/T ≤ coeff n m * rad z (bad C G) ω :=
    (show q/T = r-(r-q/T) by ring).le.trans ((le_max_left _ _).trans he)
  rw [mul_comm]
  exact (div_le_iff₀ ht').mp he'

end Planar.NP
