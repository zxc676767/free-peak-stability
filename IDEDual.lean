import IDEAngle
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDE
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e P Q Z : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R B V : Ω → ℝ} {C : Set Ω}

theorem exact (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hR : Integrable R μ) (hC : MeasurableSet C)
    (hb : Balance n s c (YJ.plus μ R) (YJ.minus (μ.restrict Cᶜ) R) (YJ.minus (μ.restrict C) R))
    (ht : Trial n s μ C R B V) :
    value n s μ C R ≤ loss n s μ R B V ∧ (loss n s μ R B V = value n s μ C R ↔
      ∀ᵐ ω ∂μ, B ω=alpha n s c C R ω ∧ V ω=gamma n s c C R ω) := by
  obtain ⟨hB,hV,ha,hm⟩ := ht
  obtain ⟨hi,hg⟩ := charge_int hR hC n s c
  have hl := IDB.cost_int hn hs hR hB hV
  have hk : Integrable (fun ω => c*(B ω+V ω-q n s*R ω)) μ := ((hB.add hV).sub (hR.const_mul (q n s))).const_mul c
  let gap := fun ω => IDB.cost n s 0 (R ω) (B ω) (V ω)+c*(B ω+V ω-q n s*R ω)-charge n s c C R ω
  have hu (ω) : gap ω = IDB.cost n s c (R ω) (B ω) (V ω)-charge n s c C R ω := by
    unfold gap
    rw [IDB.uncharge hn hs,IDB.uncharge hn hs c,zero_mul,add_zero]
  have hpos : 0 ≤ᵐ[μ] gap := by
    filter_upwards [ha] with ω hw
    change 0≤gap ω
    rw [hu]
    exact sub_nonneg.mpr (point hn hs hc R hw).1
  have hi' : Integrable gap μ := (hl.add hk).sub hi
  have hz := integral_eq_zero_iff_of_nonneg_ae hpos hi'
  have he : (∫ ω, gap ω ∂μ) = loss n s μ R B V - value n s μ C R := by
    unfold gap loss value
    erw [integral_sub (hl.add hk) hi,integral_add hl hk,integral_const_mul,hm,mul_zero,add_zero,
      hg,score_eq hn hs (YJ.plus_nn _ _) (YJ.minus_nn _ _) (YJ.minus_nn _ _) hc hb]
  rw [he] at hz
  refine ⟨sub_nonneg.mp (he ▸ integral_nonneg_of_ae hpos : 0≤loss n s μ R B V - value n s μ C R),
    sub_eq_zero.symm.trans (hz.trans ?_)⟩
  apply eventually_congr
  filter_upwards [ha] with ω hw
  change gap ω=0 ↔ _
  rw [hu,sub_eq_zero]
  exact (point hn hs hc R hw).2

end Planar.IDE