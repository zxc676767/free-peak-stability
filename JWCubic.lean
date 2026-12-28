import JWVolume

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
def lin := 2 + (Warp.P*speed-Warp.Q)/(3*Warp.V)
def quad := 4 + 4*(Warp.P*speed-Warp.Q)/(3*Warp.V) + (k-2*speed)/(6*Warp.V)
def endCoef := cubic (speed+2) 1 2 / Warp.V

theorem constants :
    0 < Warp.V ∧ 0 < lin ∧ 0 < quad ∧ 0 < endCoef ∧ lin^2-quad=energy := by
  norm_num [lin,quad,endCoef,cubic,Warp.V,Warp.P,Warp.Q,Warp.L,a,b,k,speed,energy]

theorem poly_id (t c : ℝ) :
    cubic (t+(speed+2)*c) (t+c) (t+2*c) =
    Warp.V * FG.poly 1 lin quad (fun _ => endCoef) c t := by
  norm_num [FG.poly,lin,quad,endCoef,cubic,Warp.V,Warp.P,Warp.Q,Warp.L,a,b,k,speed]
  ring

theorem poly_volume (hc : 0 ≤ c) (ht : 0 ≤ t) :
    volume.real (cut (t+(speed+2)*c) (t+c) (t+2*c)) =
      Warp.V * FG.poly 1 lin quad (fun _ => endCoef) c t := by
  rw [← poly_id,cut_volume _ _ (by positivity)]
  · unfold speed; positivity
  · unfold b;linarith only [hc,ht]

theorem series_pos {s : ℝ} (hs : 0 < 1+(↑(3:ℕ):ℝ)*s) (hc : 0 ≤ c) :
    0 < FG.series 1 s lin quad (FG.rest 1 s (fun _ => endCoef)) c 0 := by
  obtain ⟨_,hl,hq,he,_⟩ := constants
  have hp := FG.J_pos hs
  have h2 := FG.J_pos (smaller hs (by decide : 2 ≤ 3))
  have h1 := FG.J_pos (smaller hs (by decide : 1 ≤ 3))
  have h0 := FG.J_pos (smaller hs (by decide : 0 ≤ 3))
  norm_num [FG.series,FG.rest]
  positivity
end Planar.JW
