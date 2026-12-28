import OCEnergy
import OKBand
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OC
open Dimension NP KG KL.Plane OA
variable {A B C P K : Set (Space 2)} {e : E ≃L[ℝ] Space 2}
  {δ R : ℝ} {w : Space 2} {p : Dual 2}

variable {A B C : ℕ → Set (Space 2)} {w : ℕ → Space 2} {δ : ℕ → ℝ}
  {q : ℕ → ℕ} {U : Dual 2 → ℝ}
open ND JS LU LK JGTV
variable {s u v : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → LH.Map₂}
  {Z : ℕ → Space 2}

open LX
variable {J : Set (Space 2)} {G L : ℝ → ℝ} {a c d : ℝ}

theorem rigidity (hs : 0<1+2*s) (h : Roots 2 s u v)
    (ht : Limit s u v F m Z w K U) (hq : LB.QData s G L) (ha : Peak G L a)
    (hun : ∀ x, Peak G L x → x=a) (he : Test K P J G L c) (hd : |d|=1) :
    d*response s u v U P = FG.objective G L a ↔
      c=a ∧ volume.real P=0 ∧
      ∀ Q, Part K Q → d*response s u v U Q = cross K P Q / FG.objective G L a := by
  have H := energy (by norm_num;exact hs) h ht hd
  have hr := (OK.at_peak hs (OK.left hs) hq ha).2.1
  obtain ⟨hp,hl,_⟩ := he.control hs hq H.compact H.unit
  have hm : FG.objective G L c ≤ FG.objective G L a := ha.2.2 (Ioo_subset_Icc_self he.inside)
  have hh := LX.equality H hp ha.2.1 (hl.trans hm)
  simp only [tendsto_const_nhds_iff,he.mass] at hh
  rw [hh]
  constructor
  · rintro ⟨hv,hv'⟩
    have hl' := length_sq H.compact H.unit he.left
    rw [he.mass,hv] at hl'
    have hle : FG.objective G L a ≤ FG.objective G L c :=
      le_trans (le_of_sq_le_sq (by linarith only [hl']) (show 0≤LH.length K P from
        Real.sqrt_nonneg _)) hl
    have hc := hun c ⟨he.inside,ha.2.1.trans_le hle,fun _ hx => (ha.2.2 hx).trans hle⟩
    rw [hc,hr,sub_self] at hv
    exact ⟨hc,hv,hv'⟩
  rintro ⟨hc,hv,hv'⟩
  exact ⟨by rw [hc,hr,sub_self,hv],hv'⟩

end Planar.OC
