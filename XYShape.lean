import XYCollapse
import XSResult
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XY
open Dimension JS NP NJ ND Ref OD PI PZ
variable {s u v a q : ℝ} {F : ℕ → Space 2 → ℝ}
  {m : ℕ → LH.Map₂} {o w : ℕ → Space 2} {X : Set (Space 2)}
  {U : Dual 2 → ℝ} {z x : Space 2} {B L : ℝ → ℝ}
  {A : Set KG.E} {S : KG.Profile A}

def Trapezium (X : Set (Space 2)) (y : Space 2) (u : ℝ) :=
  ∃ e : KG.E ≃L[ℝ] Space 2, MeasurePreserving e volume volume ∧
    (∀ z, ‖e z‖^2=z.1^2+z.2^2) ∧ ∃ S : KG.Profile (e ⁻¹' X), Rigid S (e.symm y).1 u

theorem trapezium_of_shape (hs : 0<1+2*s) (hq : LB.QData s B L) (ha : LX.Peak B L a)
    (heq : B a^2=L (-a)*B (-a)) (h : Shape X x B L a) :
    Trapezium X x (B a/B (-a)) := by
  obtain ⟨hk,hp,_⟩ := PX.peak_data hs hq ha
  obtain ⟨e,he,hn,d,S,_,_,hl⟩ := h
  refine ⟨e,he,hn,S,?_⟩
  rcases hl with ⟨hl,ho⟩|⟨hl,ho⟩
  · obtain ⟨hh,h₀,hr,_⟩ := ordered_eq hk hp heq ho
    exact ⟨hh,.inl ⟨hl,h₀,hr⟩⟩
  obtain ⟨hh,h₀,hr,_⟩ := ordered_eq hk hp heq ho
  exact ⟨hh,.inr ⟨hl,h₀,hr⟩⟩

theorem rigid_of_saturation (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o w X U) (hk : PR.Solid X) (hz : z∈interior X)
    (hx : x∈(prof hk hz).body) (hq : LB.QData s B L) (ha : LX.Peak B L a)
    (hun : ∀ t, LX.Peak B L t → t=a)
    (ht : Tendsto (foot s u v F o w z) atTop (𝓝 x)) (hm : FlatMid s u v F m o)
    (he : Tendsto (fun j => FP.dist s (F j)/rate s F j) atTop (𝓝 (OK.sharp s B L a)))
    (heq : B a^2=L (-a)*B (-a)) : Trapezium X (z+x) (B a/B (-a)) :=
  trapezium_of_shape (by simpa using hs) hq ha heq
    (PZ.shape_of_saturation hs h hl hk hz hx hq ha hun ht hm he)

theorem saturation_iff (hs : 0<1+((2:ℕ):ℝ)*s) (hr : Roots 2 s u v)
    (ht : OC.Limit s u v F m o w X U) (hx : x∈X)
    (hq : LB.QData s B L) (ha : LX.Peak B L a)
    (hun : ∀ t, LX.Peak B L t → t=a) (hd : |q|=1)
    (heq : B a^2=L (-a)*B (-a)) :
    PX.Saturated s u v X x U B L a q ↔
      ∃ (e : KG.E ≃L[ℝ] Space 2) (S : KG.Profile (e ⁻¹' X)),
        MeasurePreserving e volume volume ∧ (∀ z, ‖e z‖^2 = z.1^2+z.2^2) ∧
        Rigid S (e.symm x).1 (B a/B (-a)) ∧
        2*q*(U (OC.form e (1,0))+U (OC.form e (-1,0))) = OC.width s u v*S.width := by
  rw [PX.two_normals_iff hs hr ht hx hq ha hun hd]
  obtain ⟨hk,hp,_⟩ := PX.peak_data (by simpa using hs) hq ha
  have hX := ht.2.2.2.2.2.1
  have hv := ht.2.2.2.2.2.2.1
  refine exists_congr fun e => exists_congr fun S => and_congr_right fun he =>
    and_congr_right fun _ => and_congr_left fun _ => ?_
  have hv' : volume.real (e ⁻¹' X)=1 :=
    (congrArg ENNReal.toReal (he.measure_preimage hX.compact.measurableSet.nullMeasurableSet)).trans hv
  exact rigid_iff hv' hk hp heq

theorem eligible_iff (hs : 0<1+2*s) (hq : LB.QData s B L) (ha : LX.Peak B L a)
    (heq : B a^2=L (-a)*B (-a)) :
    XS.Eligible S B L a ↔ volume.real A=1 ∧ S.left=0 ∧ 0∈A ∧ PX.trapezoid S ∧
      0<PX.size S 0 ∧ PX.size S 1/PX.size S 0=B a/B (-a) := by
  obtain ⟨hk,hp,_⟩ := PX.peak_data hs hq ha
  refine and_congr_right fun hv => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hw := S.pos
  have h := rigid_iff (S:=S) (t:=S.left) hv hk hp heq
  simp only [PX.Eligible,Rigid,mul_div_cancel₀ _ hw.ne',show S.left≠S.left+S.width by linarith only [hw],
    true_and,false_and, or_false,eq_self,div_le_iff₀ hw,PX.size] at h
  simpa only [mul_right_comm _ S.width,PX.size] using h
end Planar.XY
