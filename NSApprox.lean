import NSConverge
import NRApprox
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NS
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}
variable {K : ℝ → Set (Space n)} {U : ℕ → ℝ → Set (Space n)}

def values (n : ℕ) (s ε : ℝ) : Set ℝ :=
  insert 0 {x | ∃ K : ℝ → Set (Space n), Flow K ∧ NR.Planes K ∧
    V.errorV s (density s K) ≤ ε ∧ FP.dist s (density s K) = x}

def polyMod (n : ℕ) (s ε : ℝ) := sSup (values n s ε)

theorem poly_bounds (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    {ε : ℝ} (hp : 0≤ε) :
    0 ≤ polyMod n s ε ∧ polyMod n s ε ≤ FP.modulus n s ε ∧
    ∀ K : ℝ → Set (Space n), Flow K → NR.Planes K → V.errorV s (density s K) ≤ ε →
      FP.dist s (density s K) ≤ polyMod n s ε := by
  have ha : FP.modulus n s ε ∈ upperBounds (values n s ε) := by
    rintro _ (rfl|⟨K,hk,_,he,rfl⟩)
    · have hd := admissible hn hs h hp
      exact hd.1.trans hd.2.1
    refine le_csSup ?_ ⟨_,(realize hn hs hk).1,he,rfl⟩
    refine ⟨1,?_⟩
    rintro _ ⟨g,hg,_,rfl⟩
    exact JGTV.dist_le_one hg hn hs
  have he : 0 ∈ values n s ε := Or.inl rfl
  exact ⟨le_csSup ⟨_,ha⟩ he,csSup_le ⟨_,he⟩ (fun _ hx => ha hx),
    fun K hk hK hc => le_csSup ⟨_,ha⟩ (Or.inr ⟨K,hk,hK,hc,rfl⟩)⟩

theorem recovery (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hp : Pair s u v A B) :
    ∃ U : ℕ → ℝ → Set (Space n),
      Shrink U (sectionAt s u v A B) ∧ (∀ j, NR.Planes (U j)) ∧
      Tendsto (fun j => V.errorV s (density s (U j))) atTop (𝓝 (NL.energy s u v A B)) ∧
      Tendsto (fun j => BL.tv (build s u v A B) (density s (U j))) atTop (𝓝 0) ∧
      Tendsto (fun j => FP.dist s (density s (U j))) atTop (𝓝 (objective s u v A B)) := by
  obtain ⟨U,hU,hm,hc⟩ := NR.approx h.lo h.hi hp
  have H : Shrink U (sectionAt s u v A B) :=
    ⟨section_flow h.lo h.hi hp.first hp.last hp.nested hp.start,fun j => (hU j).1,hm,hc⟩
  refine ⟨U,H,fun j => (hU j).2,?_⟩
  rw [←hp.geom_dist hn hs h.lo h.hi,←hp.energy_eq hn hs h.lo h.hi]
  exact H.convergence hn hs

theorem compare_two (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    {ε η : ℝ} (hp : 0≤ε) (he : ε<η) :
    two n s u v ε ≤ polyMod n s η := by
  obtain ⟨ha,_,hb⟩ := poly_bounds hn hs h (hp.trans he.le)
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  rintro _ (rfl|⟨A,B,hp,hv,rfl⟩)
  · exact ha
  obtain ⟨U,hU,hf,hE,_,hD⟩ := recovery hn hs h hp
  rw [hp.energy_eq hn hs h.lo h.hi] at hv
  rw [hp.geom_dist hn hs h.lo h.hi]
  apply le_of_tendsto hD
  filter_upwards [hE.eventually (eventually_lt_nhds (hv.trans_lt he))] with j hj
  exact hb _ (hU.flow j) (hf j) hj.le
end Planar.NS
