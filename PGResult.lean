import PGPressure
import PHResult
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PG
open Dimension NP KG KL.Plane OA OC LP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b w : Ω → ℝ} {e : E ≃L[ℝ] Space 2} {R : ℝ} {U : Dual 2 → ℝ}
open LD NJ LY OD
variable {G : Profile₂} {X A : Set (Space 2)} {z x : Space 2}
  {M : LP.Data (σ 2)} {b₀ : Dir 2 → ℝ}
open JS LU JGTV ND Ref LK NA
variable {s u v : ℝ} {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b' : ℕ → Space 2}
  {hk : PR.Solid X} {hz : z∈interior X}
variable {β : Dir 2 → ℝ} {p g k d c a₀ : ℝ} {B L : ℝ → ℝ}

def value (s u v : ℝ) (G : Profile₂) (U : Dual 2 → ℝ) (β : Dir 2 → ℝ) :=
  (∫ ω, β ω*density G U ω ∂σ 2) / width s u v

theorem bound (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b' X U) (hx : x∈X)
    (hp : Pressure (prof hk hz) (center X x) β p g k) :
    |value s u v (prof hk hz) U β| ≤ min p (Real.sqrt (g*k)) := by
  obtain ⟨e,he⟩ := coordinates₂
  obtain ⟨M,hc⟩ := representation (prof hk hz) e
  obtain ⟨hm,hb⟩ := hp.data hc hl.2.2.2.2.2.2.1
  rw [value,hp.pair hs h hl hc,neg_div,abs_neg]
  exact PH.bound_all hs h hl hx he (hc.surface x) hp.weight (hp.balance hc) hm hb

theorem peak (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b' X U) (hx : x∈X) (ha : LX.Peak B L a₀)
    (hm : c∈Icc (-1:ℝ) 1)
    (hp : Pressure (prof hk hz) (center X x) β (B c) (L (-c)) (B (-c))) :
    |value s u v (prof hk hz) U β| ≤ FG.objective B L a₀ := by
  refine (bound hs h hl hx hp).trans ?_
  rw [mul_comm (L (-c))]
  exact ha.2.2 hm

def Represents (G : Profile₂) (β : Dir 2 → ℝ) (p : ℝ) (P : Set (Space 2)) : Prop :=
  ∀ A, LH.Body A → 2*mixed A P = ∫ ω, (p-β ω)*density G (supVal A) ω ∂σ 2

theorem repr_iff (hc : Chart G e M) (P : Set (Space 2)) :
    M.test e (fun ω => p-β ω) P ↔ Represents G β p P := by
  constructor <;> intro h A hA
  · rw [h A hA]
    exact integral_congr_ae (EventuallyEq.rfl.mul (hc.support hA))
  rw [h A hA]
  exact integral_congr_ae (EventuallyEq.rfl.mul (hc.support hA).symm)

theorem rigidity (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b' X U) (hx : x∈X)
    (hq : LB.QData s B L) (ha : LX.Peak B L a₀)
    (hun : ∀ t, LX.Peak B L t → t=a₀) (hm : c∈Ioo (-1:ℝ) 1)
    (hp : Pressure (prof hk hz) (center X x) β (B c) (L (-c)) (B (-c))) (hd : |d|=1) :
    d*value s u v (prof hk hz) U β = FG.objective B L a₀ ↔
      c=a₀ ∧ ∃ P J, LX.Test X P J B L c ∧ 0 ∈ P ∧ Represents (prof hk hz) β (B c) P ∧
        volume.real P=0 ∧ (∃ x y, x≠y ∧ P=segment ℝ x y) ∧
        ∀ Q, LX.Part X Q → (-d)*OC.response s u v U Q =
          LX.cross X P Q / FG.objective B L a₀ := by
  obtain ⟨e,he⟩ := coordinates₂
  obtain ⟨M,hc⟩ := representation (prof hk hz) e
  obtain ⟨hv,hb⟩ := hp.data hc hl.2.2.2.2.2.2.1
  have hd' : |-d|=1 := by rw [abs_neg,hd]
  rw [value,hp.pair hs h hl hc,neg_div,mul_neg,←neg_mul]
  simpa only [repr_iff hc] using PH.rigidity hs h hl hx he (hc.surface x) hq ha hun hm
    hp.weight (hp.balance hc) hv hb hd'
end Planar.PG
