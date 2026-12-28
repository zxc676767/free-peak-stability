import OWBeta
import OTFlip
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OW
open Dimension ND NP NJ OQ OR OP LU JGTV LK LT JS Ref
variable {n : ℕ} {s u v y l p q t α β : ℝ}
  {f : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {A B C : Set (Space n)}

variable {m : ℕ} {X : Set (Space (m+2))} {E : ℝ}
  {F : ℕ → Space (m+2) → ℝ} {g : Dir (m+2) → ℝ}
  {M : ℕ → Set (Space (m+2))} {e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {o w w' : ℕ → Space (m+2)} {z : Space (m+2)}

def Closure (n : ℕ) : Prop :=
  ∀ {K : Set (Space n)} {U V W : ℕ → Set (Space n)} {A B : ℕ → ℝ} {x : ℝ},
    PR.Solid K → 0∈interior K → volume.real K=1 →
    (∀ j, PR.Solid (U j)) → (∀ j, PR.Solid (V j)) → (∀ j, PR.Solid (W j)) →
    (∀ j, volume.real (U j)=1) → (∀ j, volume.real (V j)=1) → (∀ j, volume.real (W j)=1) →
    Near K U → Near K V → x∈Ioo (0:ℝ) 1 → Tendsto A atTop (𝓝 x) →
    Tendsto B atTop (𝓝 1) →
    (∀ᶠ j in atTop, ON.segment (U j) (B j • W j) (A j) ⊆ V j) → Near K W

theorem radius (hcl : Closure (m+2)) (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s)) (hy : 0<y) (hy' : y<u ∨ v<y)
    (hp : 0<p) (hq : 0<q) (ht : t∈Ioo (0:ℝ) 1) (he : t*T s y+(1-t)*T s p=T s q)
    (hp' : p=u ∨ p=v) (hq' : q=u ∨ q=v)
    (hmap : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned X
      (fun j => move (normalized (F j) p (e j) (o j)) (w j) z)
      (fun j => move (normalized (F j) q (e j) (o j)) (w' j) z)
      M (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : Moving X 0 2 g E) :
    OT.RadiusAt s u v y (coeff s y q t 0) E F := by
  have hn : 0<m+2 := by omega
  let U := fun j => move (normalized (F j) p (e j) (o j)) (w j) z
  let V' := fun j => move (normalized (F j) q (e j) (o j)) (w' j) z
  let B := fun j => OT.beta s u v y (F j)
  let x := coeff s y q t 0
  have hx : x∈Ioo (0:ℝ) 1 := coeff_in hy hp hq ht he le_rfl
  let A := fun j => max (x/2) (coeff s y q t (offsetF s u v (F j)))
  have ha : ∀ j, 0<A j := fun j => lt_of_lt_of_le (half_pos hx.1) (le_max_left ..)
  have ho := (offset_limit hn hs h).comp hf
  have hcoef : Tendsto (fun j => coeff s y q t (offsetF s u v (F j))) atTop (𝓝 x) :=
    ((ho.const_add (T s y)).const_mul t).div (ho.const_add (T s q))
      (by simpa using (T_pos s hq).ne')
  have hα : Tendsto A atTop (𝓝 x) := hcoef.congr'
    ((hcoef.eventually_const_lt (half_lt_self hx.1)).mono fun j hj => (max_eq_right hj.le).symm)
  obtain ⟨hb,D,hD,hd⟩ := beta_control hs h hf hy hy'
  have hi : ∀ᶠ j in atTop, ∃ W, PR.Solid W ∧ volume.real W=1 ∧
      ON.segment (U j) (B j • W) (A j) ⊆ V' j := by
    filter_upwards [hcoef.eventually_const_lt (half_lt_self hx.1),
      hf.eventually (near_data _ _),hf.eventually (near_cross hn hs h)] with j hj hl hh
    unfold A
    rw [max_eq_right hj.le]
    exact third hn h hl.1 hh.1 hh.2.1 hy hp hq ht he hp' hq' (hmap j)
      (o j) (w j) (w' j) z
  obtain ⟨N,hN⟩ := eventually_atTop.mp hi
  have hex (j : ℕ) : ∃ W, PR.Solid W ∧ volume.real W=1 ∧
      (N≤j → ON.segment (U j) (B j • W) (A j) ⊆ V' j) := by
    by_cases hj : N≤j
    · obtain ⟨W,h₁,h₂,h₃⟩ := hN j hj
      exact ⟨W,h₁,h₂,fun _ => h₃⟩
    exact ⟨X,hal.body,hal.unit,fun h' => (hj h').elim⟩
  choose W hw hv hh using hex
  have hc : ∀ᶠ j in atTop, ON.segment (U j) (B j • W j) (A j) ⊆ V' j :=
    eventually_atTop.mpr ⟨N,hh⟩
  have hW := hcl hal.body hal.center hal.unit hal.left hal.right hw hal.unitA hal.unitB
    hv hal.nearA hal.nearB hx hα hb hc
  have hdone := inclusion hn hal hw hv hW hx ha hα hb hD (by
    filter_upwards [hd,hc] with j hj hj'
    exact ⟨hj.1,hj.2,hj'⟩)
  refine OT.radius_from_aligned hs h hf hy hdone ((finite_iff hal.body
    (good_two hal.square)).mpr hE) hx hα ?_
  filter_upwards [hc] with j hj
  exact (measureReal_mono hj (hal.right j).compact.measure_lt_top.ne).trans_eq (hal.unitB j)
end Planar.OW
