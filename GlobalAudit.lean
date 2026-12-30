import Z9GCdf
import Z9GKernel
import Z9RBase
import Z9SBase
import Z9GRank
import Z9GScale
import Z9GMedian
import Z9RExt
import Z9RSlope
import Z9SDensity
import Z9SFTC
import Z9SMoment
import Z9STube
import Z9WD
import Z9GBase
import Z9RDerivative
import Z9ROrder
import Z9SScale
import Z9SStein
import Z9TBase
import Z9SPrimitive
import Z9Joint
import Z9MSup
import Z9Order
import Z9GResult
import Z9RMeasure
import Z9TTail
import Z9SPairing
import Z9Trend
import Z9RPair
import Z9TCov
import Z9TMoments
import Z9Frame
import Z9Rev
import Z9UGamma
import Z9UQuantile
import Z9TSingular
import Z9TFour
import Z9Push
import Z9Rank
import Z9Marginal
import Z9UCross
import Z9URatio
import Z9UResult
import Z9TSplits
import Z9Tail
import Z9Close
import Z9Result
import Z9Raw
import Lean.Util.CollectAxioms

open Lean

/- Check the transitive dependencies of each safe declaration in every listed
module in one traversal, including private and generated theorems. -/
set_option maxHeartbeats 0 in
run_cmd do
  let modules : Array Name := #[`Z9GCdf, `Z9GKernel, `Z9RBase, `Z9SBase, `Z9GRank, `Z9GScale, `Z9GMedian, `Z9RExt, `Z9RSlope, `Z9SDensity, `Z9SFTC, `Z9SMoment, `Z9STube, `Z9WD, `Z9GBase, `Z9RDerivative, `Z9ROrder, `Z9SScale, `Z9SStein, `Z9TBase, `Z9SPrimitive, `Z9Joint, `Z9MSup, `Z9Order, `Z9GResult, `Z9RMeasure, `Z9TTail, `Z9SPairing, `Z9Trend, `Z9RPair, `Z9TCov, `Z9TMoments, `Z9Frame, `Z9Rev, `Z9UGamma, `Z9UQuantile, `Z9TSingular, `Z9TFour, `Z9Push, `Z9Rank, `Z9Marginal, `Z9UCross, `Z9URatio, `Z9UResult, `Z9TSplits, `Z9Tail, `Z9Close, `Z9Result, `Z9Raw]
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut count := 0
  let mut theorems : Array Name := #[]
  for mod in modules do
    let some i := env.header.moduleNames.idxOf? mod
      | throwError "Unloaded module {mod}"
    let infos := env.header.moduleData[i]!.constants
    theorems := theorems ++ (infos.filter (·.isTheorem)).map (·.name)
    -- Unsafe compiler specializations are not proof roots. The subsequent
    -- dependency traversal itself is unrestricted.
    let entries := (infos.filter (fun x => !x.isUnsafe)).map (·.name)
    roots := roots ++ entries
    count := count + 1
  let inventory : Array Name := #[`Planar.Z9G.cdf_eq, `Planar.Z9G.factorial_pred, `Planar.Z9G.recurrence, `Planar.Z9G.succ_cdf, `Planar.Z9G.cdf_drop, `Planar.Z9G.tail, `Planar.Z9G.integral_cut, `Planar.Z9G.w_pos, `Planar.Z9G.log_change, `Planar.Z9G.mode_bound, `Planar.Z9G.shift_bound, `Planar.Z9G.primitive_deriv, `Planar.Z9G.mode_step, `Planar.Z9G.test_deriv, `Planar.Z9G.shift_step, `Planar.Z9R.profile, `Planar.Z9G.G_cdf, `Planar.Z9G.G_int, `Planar.Z9G.G_left, `Planar.Z9G.G_peak, `Planar.Z9G.c_eq, `Planar.Z9G.c_pos, `Planar.Z9G.stir_mono, `Planar.Z9G.c_mono, `Planar.Z9G.c_cap, `Planar.Z9G.loss_mono, `Planar.Z9G.L_eq, `Planar.Z9G.L_mono, `Planar.Z9G.shift_pos, `Planar.Z9G.F_anti, `Planar.Z9G.F_mono, `Planar.Z9G.F_upper, `Planar.Z9G.F_lower, `Planar.Z9G.bracket, `Planar.Z9R.ext_pos, `Planar.Z9R.Profile.cont, `Planar.Z9R.Profile.D_mono, `Planar.Z9R.Profile.D_deriv, `Planar.Z9R.Profile.tangent, `Planar.Z9R.Profile.D_nn, `Planar.Z9R.Profile.origin, `Planar.Z9R.Profile.w_nn, `Planar.Z9S.smooth_density, `Planar.Z9S.density_tail, `Planar.Z9S.first_cont, `Planar.Z9S.slope_meas, `Planar.Z9S.slope_bdd, `Planar.Z9S.kernel_bdd, `Planar.Z9S.Bounded.integrable, `Planar.Z9S.Bounded.reflect, `Planar.Z9S.Bounded.weighted, `Planar.Z9S.left_slope, `Planar.Z9S.right_slope, `Planar.Z9S.slope_primitive, `Planar.Z9S.reverse_primitive, `Planar.Z9S.scaled_meas, `Planar.Z9S.law_prob, `Planar.Z9S.smooth_prob, `Planar.Z9S.law_moments, `Planar.Z9S.smooth_moments, `Planar.Z9S.tube_meas, `Planar.Z9S.fiber_meas, `Planar.Z9S.fill_measure, `Planar.Z9S.fill_integral, `Planar.Z9S.primitive_of_fill, `Planar.Z9.wt_iff, `Planar.Z9.wt_int, `Planar.Z9.wt_mass, `Planar.Z9.wt_finite, `Planar.Z9.wt_ae, `Planar.Z9.pms, `Planar.Z9.nms, `Planar.Z9.pnn, `Planar.Z9.nnn, `Planar.Z9.part_sub, `Planar.Z9.part_i, `Planar.Z9.part_mul, `Planar.Z9.part_integral, `Planar.Z9G.four, `Planar.Z9G.L2, `Planar.Z9G.L3, `Planar.Z9R.Profile.w_meas, `Planar.Z9R.Profile.w_int, `Planar.Z9R.Profile.cdf_deriv, `Planar.Z9R.Profile.integral_Ioc, `Planar.Z9R.Profile.factor_nn, `Planar.Z9R.Profile.factor_id, `Planar.Z9R.Profile.weight_pos_arg, `Planar.Z9R.Profile.gap, `Planar.Z9R.Profile.order, `Planar.Z9S.smooth_mean, `Planar.Z9S.actual_scale, `Planar.Z9S.push_law, `Planar.Z9S.push_smooth, `Planar.Z9S.push_test, `Planar.Z9S.diff_direction, `Planar.Z9S.diff_reverse, `Planar.Z9S.Marginals.original, `Planar.Z9S.Marginals.reversed, `Planar.Z9S.fiber_mass, `Planar.Z9S.primitive, `Planar.Z9.joint_ae, `Planar.Z9.left_int, `Planar.Z9.right_int, `Planar.Z9.left_eq, `Planar.Z9.right_eq, `Planar.Z9.joint_mass, `Planar.Z9.bounded_int, `Planar.Z9M.sup_negative, `Planar.Z9.OrderedRatio.cov, `Planar.Z9.OrderedRatio.positive, `Planar.Z9.OrderedRatio.negative, `Planar.Z9.equal_mass, `Planar.Z9.OrderedRatio.cut, `Planar.Z9G.upper, `Planar.Z9G.median, `Planar.Z9G.low2, `Planar.Z9G.low3, `Planar.Z9R.orig_prob, `Planar.Z9R.orig_cdf, `Planar.Z9R.orig_neg, `Planar.Z9R.rho_law, `Planar.Z9R.Profile.weight_law, `Planar.Z9T.low_mass, `Planar.Z9T.high_mass, `Planar.Z9T.split, `Planar.Z9T.Rank.low, `Planar.Z9T.Rank.bounds, `Planar.Z9T.Rank.nn, `Planar.Z9T.Rank.support, `Planar.Z9T.Rank.concave, `Planar.Z9T.Rank.positive, `Planar.Z9S.Marginals.pairing, `Planar.Z9.Trend.finiteN, `Planar.Z9.Trend.finiteP, `Planar.Z9.Trend.finite, `Planar.Z9.Trend.massN, `Planar.Z9.Trend.massP, `Planar.Z9.Trend.total, `Planar.Z9.Trend.sep, `Planar.Z9.Trend.left, `Planar.Z9.Trend.right, `Planar.Z9.Trend.bound_int, `Planar.Z9.Trend.act, `Planar.Z9.Trend.coordinates, `Planar.Z9.Trend.first, `Planar.Z9.Trend.ordered, `Planar.Z9R.information_pair, `Planar.Z9T.covariance, `Planar.Z9T.covariance_tail, `Planar.Z9T.square_difference, `Planar.Z9T.Y_mono, `Planar.Z9T.Y_meas, `Planar.Z9T.Y_mp, `Planar.Z9T.Y_rank, `Planar.Z9T.gamma_rank, `Planar.Z9T.Contract.mono, `Planar.Z9.Frame.zord, `Planar.Z9.Frame.zi, `Planar.Z9.Frame.zm, `Planar.Z9.Frame.z0, `Planar.Z9.Frame.zxi, `Planar.Z9.Frame.zx, `Planar.Z9.Frame.ztrend, `Planar.Z9.Frame.ltrend, `Planar.Z9.Frame.lx, `Planar.Z9.rev_ms, `Planar.Z9.Trend.nz, `Planar.Z9.Trend.prob, `Planar.Z9.Trend.rev_order, `Planar.Z9.Trend.rev_act, `Planar.Z9U.g_cont, `Planar.Z9U.r_cont, `Planar.Z9U.gamma_cdf, `Planar.Z9U.gamma_zero, `Planar.Z9U.gamma_step, `Planar.Z9U.G_shift, `Planar.Z9U.gamma_shift, `Planar.Z9U.gamma_lift, `Planar.Z9U.q_le, `Planar.Z9U.q_mono, `Planar.Z9U.orig_quantile_nn, `Planar.Z9U.NoCross.quantile, `Planar.Z9T.singular, `Planar.Z9T.four, `Planar.Z9.normal, `Planar.Z9.map_moment, `Planar.Z9.det_of_order, `Planar.Z9.frame_exists, `Planar.Z9.osm, `Planar.Z9.reg_sum, `Planar.Z9.out_i, `Planar.Z9.mul_out, `Planar.Z9.regular_moment, `Planar.Z9.trend_regular, `Planar.Z9.out_bound, `Planar.Z9.ratio_mono, `Planar.Z9.neg_mass, `Planar.Z9.Frame.test_z, `Planar.Z9.Frame.mpos, `Planar.Z9.Frame.marginals, `Planar.Z9U.orig_val, `Planar.Z9U.orig_lift, `Planar.Z9U.lift_impossible, `Planar.Z9U.orig_shift, `Planar.Z9U.mismatch, `Planar.Z9U.mismatch_tail, `Planar.Z9U.g_eq, `Planar.Z9U.r_eq, `Planar.Z9U.weight_eq, `Planar.Z9U.weight_lt, `Planar.Z9U.ratio_cmp, `Planar.Z9U.increasing, `Planar.Z9U.decreasing, `Planar.Z9U.no_cross, `Planar.Z9U.contraction, `Planar.Z9T.splits, `Planar.Z9.good_ae, `Planar.Z9.good_mono, `Planar.Z9.Frame.diff, `Planar.Z9.Frame.total_z, `Planar.Z9.Frame.singular_support, `Planar.Z9.actual_pair, `Planar.Z9.Frame.last_split, `Planar.Z9.pair_data, `Planar.Z9.gap, `Planar.Z9.optimum, `Planar.Z9.least, `Planar.Z9.strict, `Planar.Z9.raw_strict, `Planar.Z9.classification, `Planar.Z9.raw_iff, `Planar.Z9.realization, `Planar.Z9.same_input, `Planar.Z9.raw_least, `Planar.Z9.raw_gap, `Planar.Z9.raw_ratios_eq, `Planar.Z9.raw_dimensional, `Planar.Z9.raw_quantile_eq, `Planar.Z9.extremal_formula, `Planar.Z9.raw_strong_iff, `Planar.Z9.raw_classification_full]
  let rootSet := Std.HashSet.ofArray roots
  let theoremSet := Std.HashSet.ofArray theorems
  for n in theorems do
    unless rootSet.contains n do
      throwError "Theorem not among safe declarations {n}"
  for n in inventory do
    unless theoremSet.contains n do
      throwError "Theorem missing from the audited roots {n}"
  logInfo m!"Public theorem inventory {inventory.size}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for ax in state.axioms do
    unless allowed.contains ax do
      throwError "Unapproved dependency {ax}"
  logInfo m!"AUDIT OK | modules {count} | safe declarations {roots.size} | theorem declarations {theorems.size} | axioms {state.axioms}"

#print axioms Planar.Z9R.information_pair
#print axioms Planar.Z9U.contraction
#print axioms Planar.Z9G.bracket
#print axioms Planar.Z9G.low3
#print axioms Planar.Z9S.Marginals.pairing
#print axioms Planar.Z9T.splits
#print axioms Planar.Z9T.singular
#print axioms Planar.Z9.Frame.marginals
#print axioms Planar.Z9.actual_pair
#print axioms Planar.Z9.pair_data
#print axioms Planar.Z9.gap
#print axioms Planar.Z9.optimum
#print axioms Planar.Z9.least
#print axioms Planar.Z9.raw_strict
#print axioms Planar.Z9.raw_iff
#print axioms Planar.Z9.classification
#print axioms Planar.Z9.realization
#print axioms Planar.Z9.raw_least
#print axioms Planar.Z9.raw_gap
#print axioms Planar.Z9.raw_ratios_eq
#print axioms Planar.Z9.raw_dimensional
#print axioms Planar.Z9.raw_quantile_eq
#print axioms Planar.Z9.extremal_formula
#print axioms Planar.Z9.raw_strong_iff
#print axioms Planar.Z9.raw_classification_full
