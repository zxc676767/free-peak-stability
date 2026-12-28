import BAQShift
import YRSigned
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension JS JGTV ND Ref BP
variable {n : ℕ} {s u v y c : ℝ} {f : Space n → ℝ}
  {F : ℕ → Space n → ℝ} {U : ℕ → Set (Space n)} {a : ℝ}


open NP NJ BL OQ
variable {K : Set (Space n)} {b : ℝ}

/-- Only eventual positivity and solidity are needed for the first variation. -/
theorem affine {k d : ℕ → ℝ} {Z : ℕ → Space n} {x : Space n}
    (hn : 0<n) (hk : PR.Solid K) (hz : 0∈interior K)
    (hh : Near K U) (hv : ∀ᶠ j in atTop, PR.Solid (U j))
    (hd : ∀ᶠ j in atTop, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hκ : ∀ᶠ j in atTop, 0<k j)
    (ha : Tendsto (fun j => (k j-1)/d j) atTop (𝓝 b))
    (hb : Tendsto (fun j => (d j)⁻¹ • Z j) atTop (𝓝 x)) :
    (∀ᶠ j in atTop, PR.Solid (shell (U j) (Z j) (k j)) ∧
      0∈interior (shell (U j) (Z j) (k j))) ∧
    YR.Strong (fun j ω => (OP.power (shell (U j) (Z j) (k j)) ω-OP.power (U j) ω)/((n:ℝ)*d j))
      (fun ω => OP.power K ω*(b+nu K 0 ω x)) := by
  let H := fun j => if PR.Solid (U j) then U j else K
  let r := fun j => if 0<k j then k j else 1
  let t := fun j => if 0<d j then d j else 1
  have hH : ∀ j, PR.Solid (H j) := by
    intro j; unfold H; split <;> assumption
  have hr : ∀ j, 0<r j := by
    intro j; unfold r; split <;> first | assumption | exact zero_lt_one
  have ht : ∀ j, 0<t j := by
    intro j; unfold t; split <;> first | assumption | exact zero_lt_one
  have hei : ∀ᶠ j in atTop, U j=H j ∧ k j=r j ∧ d j=t j := by
    filter_upwards [hv,hκ,hd] with j hj hj' hj''
    simp only [H,r,t,if_pos hj,if_pos hj',if_pos hj'',and_self]
  have hN : Near K H := by
    unfold Near at *
    refine hh.congr' ?_
    filter_upwards [hei] with j hj using by rw [hj.1]
  have ht' := hd'.congr' (show d =ᶠ[atTop] t from hei.mono fun _ hj => hj.2.2)
  have h₁ : Tendsto (fun j => (r j-1)/t j) atTop (𝓝 b) := by
    refine ha.congr' ?_
    filter_upwards [hei] with j hj using by rw [hj.2.1,hj.2.2]
  have h₂ : Tendsto (fun j => (t j)⁻¹ • Z j) atTop (𝓝 x) := by
    refine hb.congr' ?_
    filter_upwards [hei] with j hj using by rw [hj.2.2]
  obtain ⟨_,hu,hi⟩ := QB.shell_geometry hk hz hN hH ht ht' hr h₁ h₂
  constructor
  · filter_upwards [hei,hi] with j hj hi'
    rw [hj.1,hj.2.1]
    exact ⟨hu j,hi'.2⟩
  refine (YR.affine hn hk hz hN hH ht ht' hr h₁ h₂).congr ?_ (fun _ => rfl)
  filter_upwards [hei] with j hj
  intro ω
  rw [hj.1,hj.2.1,hj.2.2]

theorem fit_limit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s))
    (hv : Tendsto (fun j => (volume.real (U j)-1)/Real.sqrt (V.errorV s (F j))) atTop
      (𝓝 (-a*(n:ℝ)*YH.q n s*b)))
    (hK : PR.Solid K) (hz : 0∈interior K) (hnear : OQ.Near K U)
    (hsolid : ∀ᶠ j in atTop, PR.Solid (U j)) (x : Space n) (hy : 0<y) :
    (∀ᶠ j in atTop, PR.Solid (fit s u v (F j) (U j) a x y) ∧
      0 ∈ interior (fit s u v (F j) (U j) a x y)) ∧
    YR.Strong (fun j ω => (OP.power (fit s u v (F j) (U j) a x y) ω - OP.power (U j) ω) /
      ((n:ℝ)*Real.sqrt (V.errorV s (F j))))
      (fun ω => OP.power K ω*(a/T s y*(b+nu K 0 ω x))) := by
  let d := fun j => Real.sqrt (V.errorV s (F j))
  let t := fun j => T s y+offsetF s u v (F j)
  let r := fun j => T s y+T (-s) (shift s u v (F j) (U j))
  let k := fun j => r j/t j
  let Z := fun j => (d j*a/t j) • x
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using ((error_limit n s).comp hf).sqrt
  have hp : ∀ᶠ j in atTop, 0<d j :=
    (hf.eventually (near_data n s)).mono fun j hj => Real.sqrt_pos.mpr hj.2
  have ht : Tendsto t atTop (𝓝 (T s y)) := by
    simpa only [add_zero] using ((offset_limit hn hs h).comp hf).const_add (T s y)
  have hu := T_pos s hy
  have hm := (shift_limit hn hs h hf hv).2.2
  have ha : Tendsto (fun j => (k j-1)/d j) atTop (𝓝 (a*b/T s y)) := by
    refine (hm.div ht hu.ne').congr' ?_
    filter_upwards [ht.eventually_const_lt hu] with j hj
    have h₀ : T (-s) (shift s u v (F j) (U j))-offsetF s u v (F j) = r j - t j := by
      unfold t r;ring
    rw [Pi.div_apply,h₀,div_right_comm,sub_div,div_self hj.ne']
  have hk : ∀ᶠ j in atTop, 0<k j := by
    have hh := (ha.mul hd).add_const 1
    rw [mul_zero,zero_add] at hh
    filter_upwards [hp,hh.eventually_const_lt zero_lt_one] with j hj hj'
    rwa [div_mul_cancel₀ _ hj.ne',sub_add_cancel] at hj'
  have hb : Tendsto (fun j => (d j)⁻¹ • Z j) atTop (𝓝 ((a/T s y) • x)) := by
    refine (((tendsto_const_nhds (x:=a)).div ht hu.ne').smul (tendsto_const_nhds (x:=x))).congr' ?_
    filter_upwards [hp] with j hj
    unfold Z
    rw [Pi.div_apply,smul_smul,← mul_div_assoc,inv_mul_cancel_left₀ hj.ne']
  obtain ⟨hg,hl⟩ := affine hn hK hz hnear hsolid hp hd hk ha hb
  refine ⟨hg,hl.congr (Eventually.of_forall fun _ _ => rfl) ?_⟩
  intro ω
  rw [map_smul,smul_eq_mul]
  ring

theorem fit_geometry (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s))
    (hv : Tendsto (fun j => (volume.real (U j)-1)/Real.sqrt (V.errorV s (F j))) atTop
      (𝓝 (-a*(n:ℝ)*YH.q n s*b)))
    (hK : PR.Solid K) (hz : 0∈interior K) (hnear : OQ.Near K U)
    (hsolid : ∀ᶠ j in atTop, PR.Solid (U j)) (x : Space n) (hy : 0<y) :
    (∀ᶠ j in atTop, PR.Solid (fit s u v (F j) (U j) a x y) ∧
      0 ∈ interior (fit s u v (F j) (U j) a x y)) :=
  (fit_limit hn hs h hf hv hK hz hnear hsolid x hy).1

theorem fit_strong (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto F atTop (near n s))
    (hv : Tendsto (fun j => (volume.real (U j)-1)/Real.sqrt (V.errorV s (F j))) atTop
      (𝓝 (-a*(n:ℝ)*YH.q n s*b)))
    (hK : PR.Solid K) (hz : 0∈interior K) (hnear : OQ.Near K U)
    (hsolid : ∀ᶠ j in atTop, PR.Solid (U j)) (x : Space n) (hy : 0<y) :
    YR.Strong (fun j ω => (OP.power (fit s u v (F j) (U j) a x y) ω - OP.power (U j) ω) /
      ((n:ℝ)*Real.sqrt (V.errorV s (F j))))
      (fun ω => OP.power K ω*(a/T s y*(b+nu K 0 ω x))) :=
  (fit_limit hn hs h hf hv hK hz hnear hsolid x hy).2

end Planar.BAQ
