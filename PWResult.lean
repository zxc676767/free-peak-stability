import PWTrials
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PW
open Dimension ND JS
variable {s c C u v b : ℝ} {B L : ℝ → ℝ}
  {F : ℕ → Space 2 → ℝ} {ε : ℕ → ℝ}

open NP NJ LD LY LU OD
variable {m : ℕ → planeMap} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x : Space 2} {hk : PR.Solid X} {hz : z∈interior X}


/-- The criterion is relative to the supremum over all planar laws,
even when the approximating laws are constrained to trapezoids. -/
theorem trapezoid (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L) (hp : LX.Peak B L c)
    {A Γ : ℕ → ℝ} {W : ℕ → Space 2}
    (hf : ∀ᶠ i in atTop, 1≤A i ∧ 0≤Γ i ∧ OK.Placed s (A i) (Γ i) (W i) (F i))
    (hε : Tendsto ε atTop (𝓝[>] 0)) (hb : ∀ᶠ i in atTop, V.errorV s (F i)≤ε i) :
    Tendsto (fun j => FP.dist s (F j)/FP.modulus 2 s (ε j)) atTop (𝓝 1) ↔
      Tendsto (fun j => V.errorV s (F j)/ε j) atTop (𝓝 1) ∧
      Tendsto A atTop (𝓝ˢ (Icc (B c/B (-c)) (L (-c)/B c))) ∧
      Tendsto (fun j => W j 0/Real.sqrt (V.errorV s (F j))) atTop (𝓝 0) := by
  obtain ⟨u,v,hr⟩ := roots_exist (by decide) hs
  exact trapezoid_iff hs hq hp (PZ.sequential hs hr hq hp) hf hε hb

theorem all_laws (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L) (hp : LX.Peak B L c)
    (hr : Roots 2 s u v) (hf : ∀ j, Law s (F j)) (he : ∀ j, 0<ε j)
    (ht : Tendsto ε atTop (𝓝 0)) (hb : ∀ j, V.errorV s (F j) ≤ ε j) :
    let A := fun j => level (F j) u
    let D := fun j => level (F j) v
    Tendsto (fun j => FP.dist s (F j)/FP.modulus 2 s (ε j)) atTop (𝓝 1) ↔
      Tendsto (fun j => V.errorV s (F j)/ε j) atTop (𝓝 1) ∧
      Tendsto (fun j => NC.slack s u v (F j)/ε j) atTop (𝓝 0) ∧
      Tendsto (fun j => NL.objective s u v (A j) (D j) /
        Real.sqrt (NL.energy s u v (A j) (D j))) atTop (𝓝 (OK.sharp s B L c)) :=
  equality hs hq hp (PZ.sequential hs hr hq hp) hr hf he ht hb

/-- Along every extremizing sequence carrying a limiting geometry and
a trial family, a single diagonal of those trials is first-order optimal
for the unrestricted distance. -/
theorem fitted_optimizers (hs : 0<1+((2:ℕ):ℝ)*s) (hr : Roots 2 s u v)
    (hq : LB.QData s B L) (hp : LX.Peak B L c)
    (hl : OC.Limit s u v F m o w X U) (hx : x∈(prof hk hz).body)
    (ht : PE.Trials hk hz s u v F U x)
    (hF : Tendsto (fun j => FP.dist s (F j)/rate s F j) atTop (𝓝 (OK.sharp s B L c))) :
    let a := sInf (PE.scores hk hz s u v U x)
    a = OK.sharp s B L c ∧
    ∃ (G : ℕ → Space 2 → ℝ) (r V : ℕ → ℝ),
      (∀ᶠ j in atTop, Law s (G j) ∧ BL.mean (G j)=Center.mu 2 s ∧
        M (G j)=M (F j)*Real.exp (clockShift s u v F (r j) j) ∧
        V j∈PE.scores hk hz s u v U x) ∧
      Tendsto V atTop (𝓝 a) ∧
      Tendsto (fun j => BL.tv (F j) (G j)/rate s F j) atTop (𝓝 a) ∧
      Tendsto (fun j => (BL.tv (F j) (G j)-FP.dist s (F j))/rate s F j) atTop (𝓝 0) ∧
      Tendsto (fun j => BL.tv (F j) (G j)/FP.dist s (F j)) atTop (𝓝 1) := by
  intro a
  have ha : a=OK.sharp s B L c := by
    refine le_antisymm (PZ.fitted_bound hs hr hl hk hz hx hq hp) ?_
    by_contra! he
    obtain ⟨b,h₁,h₂⟩ := exists_between he
    obtain ⟨_,hj,hj'⟩ := ((ht.best hl).2.2 b h₁ |>.and (hF.eventually_const_lt h₂)).exists
    exact not_le.mpr hj hj'.le
  obtain ⟨G,r,V,hG,hV,hv⟩ := diagonal_trials hl ht
  change Tendsto _ atTop (𝓝 a) at hv
  refine ⟨ha,G,r,V,hG,hV,hv,?_,?_⟩
  · have h := hv.sub hF
    rw [ha,sub_self] at h
    simpa only [sub_div] using h
  have h₀ := OK.positive (s:=s) (by simpa using hs) hp
  have h := hv.div hF h₀.ne'
  rw [ha,div_self h₀.ne'] at h
  refine h.congr' ?_
  filter_upwards [hF.eventually_const_lt h₀] with j hj
  have hn : rate s F j≠0 := by
    intro he
    rw [he,div_zero] at hj
    exact lt_irrefl _ hj
  exact div_div_div_cancel_right₀ hn _ _

end Planar.PW