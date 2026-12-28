import BAGRead
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAG
open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR
variable {m : ℕ} {s u v y a b c : ℝ}
variable {K : Set (Space (m+2))} {J U : ℕ → Set (Space (m+2))} {z x p : Space (m+2)}
  {F L : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ} {E : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {O W : ℕ → Space (m+2)}

def mark (s u v : ℝ) (P : ℕ → Space (m+2) → ℝ) (O W : ℕ → Space (m+2)) (z : Space (m+2)) (j : ℕ) :=
  IBN.anchor ((T s u+offsetF s u v (P j))/(T s v+offsetF s u v (P j))) (O j) (W j) z

def Attains (s : ℝ) (P : ℕ → Space (m+2) → ℝ) (d : ℝ) : Prop :=
  ∃ Q : ℕ → Space (m+2) → ℝ,
    (∀ᶠ j in atTop, Law s (Q j) ∧ BL.mean (Q j)=Center.mu (m+2) s) ∧
    Tendsto (fun j => BL.tv (P j) (Q j)/BAH.rate s P j) atTop (𝓝 d)

theorem angular (hs : 0<1+(((m+2):ℕ):ℝ)*s)
    {A B : ℕ → Set (Space (m+2))} {d : ℕ → ℝ} (hal : Aligned K A B J d F) (hp : p∈K)
    (hc : (∫ ω, ICY.actual K p s c (ICY.raw K F b x) ω ∂IBF.weight K)=IGM.peak s K F p)
    (a : ℝ) :
    let R := ICY.raw K F b x
    let G := ICY.trial K p s c R
    (∫ y in Ioi (0:ℝ), Real.exp (-y)*T s y^(m+2)/FG.J (m+2) s 0*(a*costAt s K R G y)) =
      a*IGM.peak s K F p := by
  intro R G
  have he := BAQ.fubini (n:=m+2) (Nat.succ_pos _) hs hal hp c b x
  dsimp only at he
  rw [←hc,←he,←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _)

set_option maxHeartbeats 850000 in
theorem gauge (hs : 0<1+(((m+2):ℕ):ℝ)*s) (h : Roots (m+2) s u v) (hf : Tendsto P atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (E j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (P j) v (E j) (O j)) (-W j) z)
      (fun j => move (normalized (P j) u (E j) (O j)) (W j) z)
      J (BAH.rate s P) F) (hp : p∈K)
    (hr : IGH.Realized s (T s u/T s v) K F J (BAH.rate s P) (mark s u v P O W z) p) :
    Attains s P (factor s u v*IGM.peak s K F p/2) := by
  have hn : 0<(m+2) := Nat.succ_pos _
  have h₁ : 1<(m+2) := Nat.succ_lt_succ (Nat.succ_pos _)
  obtain ⟨b,x,c,_,_,_,hh,hu⟩ := hr
  obtain ⟨U,hU,hnear,hl,hv⟩ := hu (factor s u v) (factor_pos h).le
  have hU' : Good U := hU.mono fun _ hj => ⟨hj.1,hj.2.1⟩
  have hj : Good J := hal.pair.mono fun _ hj => ⟨hj.c,hj.c0⟩
  have hδ := trial hn hj hU' (price_int (s:=s) (u:=u) (v:=v) (c:=c) (b:=b) (x:=x) hal hp) hl
  have hv' := trial_volume hn hal hv
  let R := ICY.raw K F b x
  let L := ICY.trial K p s c R
  have ht := BAH.trial (o:=O) (w:=W) (z:=z) (x:=x) (U:=U)
    (L:=fun y => factor s u v*costAt s K R L y)
    hn hs h hf he (hU.mono fun _ hj => ⟨hj.1,hj.2.2⟩) hv'
    (fun _ hy => at_height (x:=x) hs h hf he hal hU' hnear hδ hv' hy)
    (fun _ hg => control h₁ hs h hf he hal hU' hnear hδ hv' hg)
  obtain ⟨Q,hQ,hq⟩ := ht.2.1
  refine ⟨Q,hQ.mono fun _ hj => ⟨hj.1,hj.2.1⟩,?_⟩
  have hi := angular hs hal hp hh (factor s u v)
  dsimp only at hi
  rw [←hi]
  exact hq

end Planar.BAG
