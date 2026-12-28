import BADAll
import BAGRates
import BAHTrial
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAG
open Dimension ND NP NJ OP OT OQ BL HG
variable {n : ℕ} {A B C K Y : Set (Space n)} {a r b c t l d : ℝ}
  {S H J U : ℕ → Set (Space n)} {δ : ℕ → ℝ} {F : Dir n → ℝ}
  {ω : Dir n} {p : Dual n}
open Ref JS LU
variable {s u v y : ℝ} {f g : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {o w z x : Space n} {D N : ℝ}
open YR
variable {G : Dir n → ℝ} {P Q : ℕ → Space n → ℝ} {E : ℕ → Space n ≃L[ℝ] Space n}
  {O W : ℕ → Space n}

theorem priced {l r q M : ℝ} (hn : 0<d) (he : 0≤r)
    (hk : 0≤b) (hs : b^n≤M) (hD : 0≤D) (hq : 0≤q)
    (hi : l^n*a ≤ l^n*c+D*d*q^n) :
    r*(b*l)^n*a/d ≤ r*(M*D*q^n)+1*(r*(b*l)^n*c/d) := by
  rw [mul_pow,one_mul,add_div' _ _ _ hn.ne',div_le_div_iff_of_pos_right hn]
  linarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0≤r*b^n),
    mul_le_mul_of_nonneg_right hs (by positivity : 0≤r*D*d*q^n)]

theorem control [Nontrivial (Space n)] (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (h : Roots n s u v) (hf : Tendsto P atTop (near n s))
    (he : ∀ j, MeasurePreserving (E j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (P j) v (E j) (O j)) (-W j) z)
      (fun j => move (normalized (P j) u (E j) (O j)) (W j) z)
      J (BAH.rate s P) F)
    (hu : Good U) (hnear : Near K U)
    (hδ : Diff U J (BAH.rate s P) G)
    (hv : Tendsto (fun j => (volume.real (U j)-1)/BAH.rate s P j) atTop
      (𝓝 (-a*(n:ℝ)*YH.q n s*b)))
    (hm : ∀ᶠ j in atTop, BAQ.Matches s u v (P j) (Q j) (E j) (O j) (W j) z (U j) a x) :
    ∃ C>0, ∃ A≥0, BAH.Dominated s u v P Q (fun j => BAQ.shift s u v (P j) (U j)) C A := by
  have hn' : 0<n := by omega
  obtain ⟨r,hr,hr'⟩ := uniform_ball hal.body hal.center hu hnear
  obtain ⟨M,hM,h₁⟩ := bounded hn' hal.pos hu (hal.pair.mono fun _ hj => ⟨hj.c,hj.c0⟩) hδ
  obtain ⟨N,hN,h₂⟩ := ends hn hal
  have ht := (BAQ.shift_limit hn' hs h hf hv).2.2.abs
  let D := |a*b|+1+|a| *‖x‖/r
  have hD : 0<D := by unfold D; positivity
  have hD' : |a*b|<D := by
    unfold D
    exact lt_add_of_lt_of_nonneg (lt_add_one _) (by positivity)
  have hx : |a| *‖x‖ ≤ D*r :=
    (div_le_iff₀ hr).mp (le_add_of_nonneg_left (by positivity))

  have hv' := hv.mul hal.scale
  rw [mul_zero] at hv'
  have ht' := ((slope_limit hn' hs h).comp hf).pow n
  have hL : 0<target n s^n+1 := by have := target_pos hs; positivity
  have hC := BAD.constant_pos h hD hN hM
  refine ⟨(target n s^n+1)*BAD.constant n s u v D N M,mul_pos hL hC,1,zero_le_one,?_⟩
  filter_upwards [hf.eventually (near_data n s),hf.eventually (near_cross hn' hs h),
    ((offset_limit hn' hs h).comp hf).eventually_lt_const zero_lt_one,hal.pair,hu,hm,h₁,h₂,
    ht.eventually_lt_const hD',hr',hal.scale.eventually_lt_const zero_lt_one,
    hv'.eventually_lt_const zero_lt_one,ht'.eventually_lt_const (lt_add_one _)]
    with j hj hc hc' hp hk hg hM' hN' hi hball hd hvj hl y hy hy'
  have hpos := hal.pos j
  rw [div_mul_cancel₀ _ hpos.ne'] at hvj
  have hvj' : volume.real (U j)≤2 := by linarith only [hvj]
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)] at hi
  have hb := BAD.all_heights hn' h hj.1 hc.1 hc.2.1 hc'.le (he j) hy rfl rfl hp
    (hal.unitA j) hN' hM' hg hy' hk.1 hr hball hD hpos hd.le rfl
    ((div_lt_iff₀ hpos).mp hi).le hx hvj'
  rw [BAH.term,BAH.gap_chart hn' hj.1 hc.1 hc.2.1 (he j) hy hg.1 (O j) (W j) z,
    BAH.residue_chart hn' hj.1 hc.1 hc.2.1 (he j) hy (O j) (W j) z]
  exact priced hpos (Real.exp_pos _).le hc.1.le hl.le hC.le
    (add_nonneg zero_le_one (T_pos s hy).le) hb

end Planar.BAG
