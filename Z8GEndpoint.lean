import Z8GCells

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8G
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ} {p q a b c r h u v C k m t y L : ℝ}

local notation "I" => Ioi (0:ℝ)

open Z8D QC
variable {x T : ℝ}

/-- Data at the left endpoint of the probability interval. -/
def posLimit (x T v : ℝ) : Prop :=
  0 ≤ v ∧ (v = 0 ∨
  (0 < x ∧ 1 < T ∧ v^2*(1+2*(1-x)/x*(T/(T-1))^2) ≤ 1))

def negLimit (x T v : ℝ) : Prop :=
  0 ≤ v ∧ (3 ≤ v ∨ (0 < x ∧
    ∀ i : Fin 6,
      let l := (i.val:ℝ)/6
      let m := ((i.val:ℝ)+1)/6
      let t := (T-x)/(1-x)
      t < m → (m-t)^2 ≤ v^2 * denom x (1-x) m t l))

theorem logOrder (hq : 0 < q) (he : p+q=1) (hx : x ≤ p) (hT : T ≤ -Real.log (1-x)) :
    T ≤ -Real.log q :=
  hT.trans (neg_le_neg (Real.log_le_log hq (by linarith)))

theorem yLimit (hs : positive p q C y k) (hx : x ≤ p) (hT : T ≤ -Real.log (1-x))
    (hv : posLimit x T v) : v ≤ y := by
  obtain ⟨hp,hq,he,_,_,_,_,hy,hh⟩ := hs
  rcases hv with ⟨hv,h|⟨hx',ht,hv'⟩⟩
  · exact h.le.trans hy
  have hl := logOrder hq he hx hT
  have h' := hh (ht.trans_le hl)
  apply pos_reduce hp (by linarith) hx' hx ht hl hy hv hv'
  rwa [show 1-p=q by linarith]

theorem denomPos {l : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hm : 0 < m) (hh : 0 ≤ h) (hl : 0 ≤ l) : 0 < denom p q m h l := by
  unfold denom
  positivity

theorem uLimit (hs : negative p q C u k) (hx : x ≤ p)
    (ht : x ≤ T) (hT : T ≤ -Real.log (1-x)) (hv : negLimit x T v) : u ≤ v := by
  obtain ⟨hp,_,hq,he,_,_,_,_,hu,_,_,i,hi⟩ := hs
  rcases hv with ⟨hv,h|⟨hx',hv'⟩⟩
  · exact hu.2.trans h
  let l := (i.val:ℝ)/6
  let m := ((i.val:ℝ)+1)/6
  let t := (T-x)/(1-x)
  let z := (-Real.log q-p)/q
  have hm : 0 < m := by unfold m;positivity
  have hl : 0 ≤ l := by unfold l;positivity
  have hq' : 0 < 1-x := by linarith
  have hn : 0 ≤ t := div_nonneg (sub_nonneg.mpr ht) hq'.le
  have hh := denom_mono hx' (by linarith : p < 1) hx ht hT hm.le hl
  rw [show 1-p=q by linarith] at hh
  have h₁ : z < m ∧ u^2*denom p q m z l ≤ (m-z)^2 := hi
  exact neg_reduce hu.1.le hv h₁.1.le hh.1 (denomPos hx' hq' hm hn hl)
    hh.2 h₁.2 (hv' i (hh.1.trans_lt h₁.1))

end Planar.Z8G
