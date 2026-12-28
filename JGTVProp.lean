import JGTVNested

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

def response (n : ℕ) (s u : ℝ) :=
  (((T s 4+1)*(T s u+T s 4))/((T s 3-T s 2)*T s u))^n

theorem response_pos (s : ℝ) (hu : 0<u) (n : ℕ) : 0 < response n s u := by
  have ht := T_pos s hu
  have hp := T_pos s (by norm_num : (0:ℝ)<4)
  have hd := sub_pos.mpr (T_strict s (by norm_num : (2:ℝ)<3))
  unfold response
  positivity

theorem response_bound (ha : a∈Ioo (1:ℝ) 2) (hb : b∈Ioo (3:ℝ) 4)
    (hc : 0≤c) (hc' : c≤1) (hu : 0<u) (s : ℝ) (n : ℕ) :
    (ratio (T s a) (T s b) c (T s u))^n ≤ response n s u := by
  have ha' := T_strict s ha.2
  have hb' := T_strict s hb.1
  have hb'' := T_strict s hb.2
  have hp := T_pos s hu
  have hq := T_pos s (show 0<b by linarith only [hb.1])
  have hd := sub_pos.mpr (T_strict s (by norm_num : (2:ℝ)<3))
  have hd' : 0<T s b-T s a := by linarith only [hd,ha',hb']
  unfold response ratio
  refine pow_le_pow_left₀ (by positivity) ?_ n
  have htop := mul_le_mul (add_le_add hb''.le hc') (add_le_add_left hb''.le (T s u))
    (by positivity) (by linarith only [hq,hb''])
  have hbot := mul_le_mul (sub_le_sub hb'.le ha'.le) (le_add_of_nonneg_right (a:=T s u) hc)
    hp.le hd'.le
  have := hq.trans hb''
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul htop hbot (by positivity) (by positivity)

theorem propagate (hf : Law s f) (hn : 0<n) (hu : 0<u) (hv : u<v)
    (hk : 0<JS.slopeF s u v f) (hc : 0≤JS.offsetF s u v f)
    (hc' : JS.offsetF s u v f≤1) (z : Space n)
    (ha : a∈Ioo (1:ℝ) 2) (hb : b∈Ioo (3:ℝ) 4)
    {p q : ℝ} (hd : delta (H s u v f z a) (H s u v f z b) ≤ p)
    (hq : |1-volume.real (H s u v f z b)|≤q) :
    discrepancy s u v f z ≤ 2*q+4*(response n s u + response n s v)*p := by
  have hab : a<b := by linarith only [ha.2,hb.1]
  have h₁ := scale_pos hf hk
  have hp := (delta_nn _ _).trans hd
  have hu' := H_unit hf hn hu hv hk z
  let K := H s u v f z
  have hk' (x : ℝ) (hx : 0<x) : IsCompact (K x) :=
    (body_solid hf h₁ hc z (MT.T_mem s hx)).compact
  have hj (x : ℝ) (hx : 0<x) (he : volume.real (K x)=1) :
      delta (K x) (K b) ≤ q + 4*response n s x*p := by
    have h := normalized hf hc h₁ z (MT.T_mem s (zero_lt_one.trans ha.1))
      (MT.T_mem s (by linarith only [hb.1] : 0<b)) (MT.T_mem s hx) (T_strict s hab)
    refine h.trans (add_le_add ?_ (mul_le_mul (mul_le_mul_of_nonneg_left
      (response_bound ha hb hc hc' hx s n) (by norm_num)) hd (delta_nn _ _)
        (mul_pos (by norm_num) (response_pos s hx n)).le))
    change |volume.real (K x)-volume.real (K b)|≤q
    rwa [he]
  have ht := delta_triangle (hk' u hu) (hk' b (by linarith only [hb.1])) (hk' v (hu.trans hv))
  rw [delta_symm (K b) (K v)] at ht
  exact ht.trans ((add_le_add (hj u hu hu'.1) (hj v (hu.trans hv) hu'.2)).trans_eq (by ring))

end Planar.JGTV
