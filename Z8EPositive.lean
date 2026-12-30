import Z8EScale
import Z8EPoint
noncomputable section
open Set
namespace Planar.Z8E
set_option maxHeartbeats 800000

variable {K l h d a b x y z c p q w t r m : ℝ} {n : ℕ}


open QC

def top (t : ℝ) := Phi t * (1-Phi t) / phi t
def base (t : ℝ) := (1-Phi t)*(TG.K/2)
def sec (t : ℝ) := (top t-base t)/t

theorem top_bound (t : ℝ) : top t ≤ TG.K/4 := by
  rw [top,div_le_iff₀ (phi_pos t),phi,Phi]
  have hk := TG.K_pos
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (TG.inequality t) hk.le]

theorem sec_upper {a : ℝ} (ht : 0 < t) (h : TG.H t ≤ TG.K/2 + 2*a*t) :
    sec t ≤ a := by
  rw [sec,div_le_iff₀ ht,base,Phi,sub_mul,one_mul,show
    TG.H t/TG.K * (TG.K/2) = TG.H t/2 by have := TG.K_pos; field_simp]
  linarith only [top_bound t,h]

theorem extend_H (hx : 0 < x) (he : x ≤ t) (h : TG.H x ≤ TG.K/2 + 2*a*x) :
    TG.H t ≤ TG.K/2 + 2*a*t := by
  obtain ⟨u,hu,h₁⟩ := TZ.mvt hx.le (fun x _ => TG.H_deriv x)
  obtain ⟨v,hv,h₂⟩ := TZ.mvt he (fun x _ => TG.H_deriv x)
  rw [TG.H_zero] at h₁
  have h₃ : TG.G u ≤ 2*a :=
    le_of_mul_le_mul_right (by linarith only [h,h₁]) hx
  have h₄ := (TG.G_antitone hu.1 (hx.le.trans hv.1) (hu.2.trans hv.1)).trans h₃
  linarith only [h,h₂,mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr he)]

theorem sec_small (ht : 0 < t) : sec t ≤ 1/2 := by
  apply sec_upper ht
  obtain ⟨u,hu,h⟩ := TZ.mvt ht.le (fun x _ => TG.H_deriv x)
  rw [TG.H_zero] at h
  have hm := TG.G_antitone (show 0 ∈ Ici (0:ℝ) from mem_Ici.mpr le_rfl) hu.1 hu.1
  rw [TG.G_zero] at hm
  linarith only [h,mul_le_mul_of_nonneg_right hm ht.le]

theorem sec_half (ht : 1/2 ≤ t) : sec t ≤ 0.48 := by
  apply sec_upper (by linarith)
  apply extend_H (by norm_num) ht
  have h := Z8B.H_upper (by norm_num : (0:ℝ) ≤ 1/2)
  unfold Z8B.upperPoly Z8B.approx at h
  linarith only [h]

theorem sec_one (ht : 1 ≤ t) : sec t ≤ 0.428 := by
  apply sec_upper (by linarith)
  apply extend_H (by norm_num) ht
  have h := Z8B.H_upper (by norm_num : (0:ℝ) ≤ 1)
  unfold Z8B.upperPoly Z8B.approx at h
  linarith only [h]

theorem sec_far (ht : 1.5 ≤ t) : sec t ≤ 0.38 := by
  apply sec_upper (by linarith)
  apply extend_H (by norm_num) ht
  have h := Z8B.H_upper (by norm_num : (0:ℝ) ≤ 1.5)
  unfold Z8B.upperPoly Z8B.approx at h
  linarith only [h]
theorem phi_decr (ha : 0 ≤ a) (hab : a ≤ b) : phi b ≤ phi a :=
  div_le_div_of_nonneg_right (TG.G_antitone ha (ha.trans hab) hab) TG.K_pos.le

theorem G_double (x : ℝ) : TG.G (2*x) = TG.G x^4 := by
  rw [TG.G,TG.G,← Real.exp_nat_mul]
  norm_num
  ring_nf

theorem phi_near : 0.18 ≤ phi 1.2 := by
  rw [phi,le_div_iff₀ TG.K_pos]
  linarith only [Z8B.pi_bracket.2,Z8B.G_sextic (by norm_num : (0:ℝ) ≤ 1.2)]

theorem phi_mid : 0.1 ≤ phi 1.56 := by
  rw [phi,le_div_iff₀ TG.K_pos,show (1.56:ℝ) = 2 * 0.78 by norm_num,G_double]
  have h := Z8B.G_sextic (by norm_num : (0:ℝ) ≤ 0.78)
  linarith only [Z8B.pi_bracket.2,pow_le_pow_left₀ (by norm_num) h 4]

theorem phi_far : 0.077 ≤ phi 1.8 := by
  rw [phi,le_div_iff₀ TG.K_pos,show (1.8:ℝ) = 2 * 0.9 by norm_num,G_double]
  have h := Z8B.G_sextic (by norm_num : (0:ℝ) ≤ 0.9)
  linarith only [Z8B.pi_bracket.2,pow_le_pow_left₀ (by norm_num) h 4]

theorem sec_global (ht : 0 < t) : sec t - 1/2*t*phi (6/5*t) ≤ factor t := by
  have hn : 0 ≤ 1/2*t*phi (6/5*t) := by have := phi_pos (6/5*t); positivity
  rw [factor,abs_of_pos ht]
  split_ifs with h h'
  · linarith only [hn,sec_small ht]
  · have he := phi_near.trans (phi_decr (by positivity : 0 ≤ 6/5*t) (by linarith))
    have h₁ := (lt_of_not_ge h).le
    linarith only [sec_half h₁,mul_le_mul_of_nonneg_left he ht.le,h₁]
  have h₁ := (lt_of_not_ge h').le
  rcases le_total t 1.3 with e|e
  · have he := phi_mid.trans (phi_decr (by positivity : 0 ≤ 6/5*t) (by linarith))
    linarith only [sec_one h₁,mul_le_mul_of_nonneg_left he ht.le,h₁]
  rcases le_total t 1.5 with g|g
  · have he := phi_far.trans (phi_decr (by positivity : 0 ≤ 6/5*t) (by linarith))
    linarith only [sec_one h₁,mul_le_mul_of_nonneg_left he ht.le,e]
  linarith only [sec_far g,hn]

theorem positive_factor (hb : 25/36 ≤ b) (hu : b ≤ 1) (ht : 0 < t)
    (hx : x ≤ (1-b)*sec t) :
    x + Phi t - Phi (t/Real.sqrt b) ≤ factor t*(1-b) := by
  linarith only [hx,(normal_scale hb hu ht.le).1,
    mul_le_mul_of_nonneg_right (sec_global ht) (sub_nonneg.mpr hu)]

end Planar.Z8E