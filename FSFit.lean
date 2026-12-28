import FSArm
import FSStats
import FSOArms
import FSFreeCap
import FSScaling

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε a b : ℝ} {f g : Space n → ℝ}
variable {R S : ℝ → ℝ} {α β : ℝ} {A : ℝ → ℝ}
open CX
variable {l u v : ℝ}

variable {f : Space 1 → ℝ}

theorem fit (hf : Law s f) (hs : 0 < 1+s) :
    ∃ d q h : ℝ, 0 ≤ q ∧ q+(1+s)*d^2=(1+s)*V.errorV s f ∧ 0 ≤ h ∧
    h ≤ (1+s)*d+factor s*q ∧
    (h < 1 → ∃ g : Space 1 → ℝ, Law s g ∧ BL.ProfileOf g (high s (h/((1+s)*(1-h)))) ∧
      M g = M f ∧ BL.tv f g ≤ q/2) := by
  obtain ⟨R,S,hr,ht,he,hg⟩ := FSO.arms hf hs
  obtain ⟨a,u,ha,hu,hR,eR,bR,dR⟩ := arm hs hr
  obtain ⟨b,v,hb,hv,hS,eS,bS,dS⟩ := arm hs ht
  obtain ⟨hm,hb',hq⟩ := stats hf hs hr ht he
  refine ⟨_,_,a+b,add_nonneg hR hS,hq,add_nonneg ha hb,?_,?_⟩
  · rw [← hb',mul_add,add_add_add_comm]
    exact add_le_add bR bS
  intro hh
  have hm' : a+b+(u+v)/(1+s) = 1 := by rw [add_div,add_add_add_comm,eR,eS,hm]
  have huv : u+v = (1+s)*(1-(a+b)) := by
    rw [mul_comm]
    exact (div_eq_iff hs.ne').mp (by linarith only [hm'])
  obtain ⟨g,hg',hp,hM,hv'⟩ := hg a b u v ha hb hu hv hm' (by rw [huv];exact mul_pos hs (sub_pos.mpr hh))
  rw [huv] at hp
  refine ⟨g,hg',hp,hM,?_⟩
  rw [hv',add_div]
  exact add_le_add (div_le_div_of_nonneg_right dR (by norm_num))
    (div_le_div_of_nonneg_right dS (by norm_num))

theorem upper (hs : 0 < 1+s) (B : ℝ) (hB : (1+s)/2 < B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ f : Space 1 → ℝ, Law s f → V.errorV s f ≤ ε → FP.dist s f ≤ B*ε := by
  obtain ⟨b,hb,hb'⟩ := exists_between hB
  obtain ⟨δ,hδ,hc⟩ := cap_bound hs hb
  have hc' : 0 ≤ factor s := mul_nonneg hs.le (Real.exp_pos _).le
  filter_upwards [scaling hs hc' hδ hb hb'] with ε hε
  intro f hf he
  obtain ⟨d,q,h,hq,eq,hh,hs',hfit⟩ := fit hf hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hε d q h hq (eq.le.trans (mul_le_mul_of_nonneg_left he hs.le)) hh hs'
  obtain ⟨g,hg,hp,_,ht⟩ := hfit h₁
  exact (hc _ h₂ h₃ f g hf hg hp).trans ((add_le_add_right ht _).trans h₄)

end Planar.FS
