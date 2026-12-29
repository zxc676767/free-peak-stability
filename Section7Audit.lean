import Z7PBase
import Z7DTail
import Z7LCov
import Z7LCross
import Z7NLower
import Z7DDefs
import Z7NStream
import Z7PArray
import Z7PCurve
import Z7PFirst
import Z7PPerspective
import Z7PScore
import Z7DGap
import Z7LClip
import Z7PNoise
import Z7DFirst
import Z7DMoments
import Z7DWeights
import Z7NLat
import Z7NEnd
import Z7PPush
import Z7DOptimal
import Z7LGamma
import Z7LQuant
import Z7NCoupled
import Z7NShape
import Z7PShape
import Z7LRate
import Z7DLimit
import Z7NLimit
import Z7PCert
import Z7LCDF
import Z7PRealize
import Z7LLift
import Z7NResult
import Z7LResult
import Z7DVersion
import Lean.Util.CollectAxioms

open Lean

/- Check the transitive dependencies of each safe declaration in every listed
module in one traversal, including private and generated theorems. -/
set_option maxHeartbeats 0 in
run_cmd do
  let modules : Array Name := #[`Z7PBase, `Z7DTail, `Z7LCov, `Z7LCross, `Z7NLower, `Z7DDefs, `Z7NStream, `Z7PArray, `Z7PCurve, `Z7PFirst, `Z7PPerspective, `Z7PScore, `Z7DGap, `Z7LClip, `Z7PNoise, `Z7DFirst, `Z7DMoments, `Z7DWeights, `Z7NLat, `Z7NEnd, `Z7PPush, `Z7DOptimal, `Z7LGamma, `Z7LQuant, `Z7NCoupled, `Z7NShape, `Z7PShape, `Z7LRate, `Z7DLimit, `Z7NLimit, `Z7PCert, `Z7LCDF, `Z7PRealize, `Z7LLift, `Z7NResult, `Z7LResult, `Z7DVersion]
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
  let inventory : Array Name := #[`Planar.Z7P.first_mem, `Planar.Z7P.scale_pos, `Planar.Z7P.stretch_pos, `Planar.Z7P.first_meas, `Planar.Z7P.stretch_meas, `Planar.Z7P.L_meas, `Planar.Z7P.lat_meas, `Planar.Z7P.block_meas, `Planar.Z7D.conditioned_mean, `Planar.Z7D.drop_pos, `Planar.Z7D.tail_bound, `Planar.Z7.poscov, `Planar.Z7.zm, `Planar.Z7.lp, `Planar.Z7.head, `Planar.Z7.head_add, `Planar.Z7.rep, `Planar.Z7.gapint, `Planar.Z7.gap_head, `Planar.Z7.gap_tail, `Planar.Z7.gap_start, `Planar.Z7.negpoint, `Planar.Z7.positive_head, `Planar.Z7.crossing, `Planar.Z7.base_dom, `Planar.Z7N.small_error, `Planar.Z7N.shape_error, `Planar.Z7N.edge, `Planar.Z7N.local_area, `Planar.Z7N.cdf_product, `Planar.Z7N.gamma_gap, `Planar.Z7N.gamma_kol, `Planar.Z7N.height_uniform, `Planar.Z7N.uniform, `Planar.Z7N.dimension_order, `Planar.Z7P.budget_eq, `Planar.Z7P.variance_eq, `Planar.Z7P.L_mem, `Planar.Z7P.L_int, `Planar.Z7P.M_mem, `Planar.Z7P.centered_bound, `Planar.Z7P.varL_int, `Planar.Z7P.varL_bounds, `Planar.Z7P.covL_major, `Planar.Z7P.covL_int, `Planar.Z7P.covL_bounds, `Planar.Z7N.Good.measurable, `Planar.Z7N.Good.prob, `Planar.Z7N.stream_at, `Planar.Z7N.initial_same, `Planar.Z7N.Good.cut_law, `Planar.Z7N.Good.append, `Planar.Z7N.Good.empty_initial, `Planar.Z7N.Good.past, `Planar.Z7N.Good.prefixes, `Planar.Z7N.Good.series, `Planar.Z7P.product_meas, `Planar.Z7P.product_nn, `Planar.Z7P.pull_density, `Planar.Z7P.product_law, `Planar.Z7P.curve_deriv, `Planar.Z7P.slope_deriv, `Planar.Z7P.curve_concave, `Planar.Z7P.init_meas, `Planar.Z7P.init_pos, `Planar.Z7P.init_nn, `Planar.Z7P.init_log, `Planar.Z7P.init_pull, `Planar.Z7P.first_push, `Planar.Z7P.energy_eq, `Planar.Z7P.perspective_le, `Planar.Z7P.perspective_anti, `Planar.Z7P.energy_le, `Planar.Z7P.score_mp, `Planar.Z7P.take_pos, `Planar.Z7P.score_mom, `Planar.Z7D.c_pos, `Planar.Z7D.normal_gap, `Planar.Z7D.weighted_cdf, `Planar.Z7D.lower_example, `Planar.Z7D.calibrate, `Planar.Z7D.large_floor, `Planar.Z7D.uniform_deficit, `Planar.Z7D.prescribed_deficit, `Planar.Z7.ramp_meas, `Planar.Z7.ramp_one, `Planar.Z7.ramp_flip, `Planar.Z7.ramp_int, `Planar.Z7.ramp_mul, `Planar.Z7.Pair.neg, `Planar.Z7.Pair.low, `Planar.Z7.Pair.high, `Planar.Z7.tail_integral, `Planar.Z7.survival_integral, `Planar.Z7.survival_integrable, `Planar.Z7.memoryless_interval, `Planar.Z7.denoise, `Planar.Z7P.skewFirst_pos, `Planar.Z7P.first_moments_exact, `Planar.Z7P.first_moments, `Planar.Z7P.lat_three, `Planar.Z7P.lat_moments, `Planar.Z7P.good_exists, `Planar.Z7P.Good.D_pos, `Planar.Z7P.Good.rad_pos, `Planar.Z7P.Good.rad_le, `Planar.Z7P.Good.rad_sq, `Planar.Z7P.Good.gam_le, `Planar.Z7P.Good.curvature, `Planar.Z7P.Good.wt_bound, `Planar.Z7P.Good.wt_lower, `Planar.Z7P.Good.wt_pos, `Planar.Z7P.Good.wt_le, `Planar.Z7P.Good.budget_bound, `Planar.Z7N.rad_pos, `Planar.Z7N.rad_zero, `Planar.Z7N.log_ratio, `Planar.Z7N.log_limit, `Planar.Z7N.mean_limit, `Planar.Z7N.latent_limit, `Planar.Z7N.sum_meas, `Planar.Z7N.limit_cdf, `Planar.Z7N.nongaussian, `Planar.Z7N.ends_strict, `Planar.Z7N.scale_sq, `Planar.Z7N.scale_top, `Planar.Z7N.past_limit, `Planar.Z7N.Good.endpoint, `Planar.Z7N.Good.decompose, `Planar.Z7N.msize_pos, `Planar.Z7N.msize_succ, `Planar.Z7N.msize_top, `Planar.Z7N.size_ratio, `Planar.Z7N.size_scale, `Planar.Z7P.dens_meas, `Planar.Z7P.move_meas, `Planar.Z7P.scale_lin, `Planar.Z7P.fiber, `Planar.Z7P.push, `Planar.Z7D.no_sublinear_replacement, `Planar.Z7.bias, `Planar.Z7.gamma_lift, `Planar.Z7.step_call, `Planar.Z7.ramp_step, `Planar.Z7.ramp_bias, `Planar.Z7.qmono, `Planar.Z7.contract, `Planar.Z7.momentsQ, `Planar.Z7.paired, `Planar.Z7N.mixture, `Planar.Z7N.coupled, `Planar.Z7N.var_ratio, `Planar.Z7N.cov_zero, `Planar.Z7N.budget_limit, `Planar.Z7N.residual_pos, `Planar.Z7N.shape_top, `Planar.Z7N.shape_scale, `Planar.Z7P.domain_convex, `Planar.Z7P.dens_nn, `Planar.Z7P.dens_pos, `Planar.Z7P.dens_log, `Planar.Z7P.shape, `Planar.Z7.Lpos, `Planar.Z7.normal, `Planar.Z7.root_le, `Planar.Z7.normal_step, `Planar.Z7.qapprox, `Planar.Z7N.normalized_limit, `Planar.Z7N.good_blocks, `Planar.Z7N.limiting_moments, `Planar.Z7N.skew_pos, `Planar.Z7N.target_not_normal, `Planar.Z7N.weak, `Planar.Z7N.failure, `Planar.Z7P.move_cert, `Planar.Z7P.part_cert, `Planar.Z7.price_formula, `Planar.Z7.price_bound, `Planar.Z7.bound_q, `Planar.Z7.bound_cdf, `Planar.Z7P.full_cert, `Planar.Z7.lifted_linear, `Planar.Z7.universal_pos, `Planar.Z7.scale_num, `Planar.Z7N.calibrated, `Planar.Z7N.exact_process, `Planar.Z7N.no_smaller_dimension, `Planar.Z7.linear, `Planar.Z7.linear_bound, `Planar.Z7D.usc_version, `Planar.Z7D.linear_raw, `Planar.Z7D.linear_marginal]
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

#print axioms Planar.Z7P.first_mem
#print axioms Planar.Z7P.scale_pos
#print axioms Planar.Z7P.stretch_pos
#print axioms Planar.Z7P.first_meas
#print axioms Planar.Z7P.stretch_meas
#print axioms Planar.Z7P.L_meas
#print axioms Planar.Z7P.lat_meas
#print axioms Planar.Z7P.block_meas
#print axioms Planar.Z7D.conditioned_mean
#print axioms Planar.Z7D.drop_pos
#print axioms Planar.Z7D.tail_bound
#print axioms Planar.Z7.poscov
#print axioms Planar.Z7.zm
#print axioms Planar.Z7.lp
#print axioms Planar.Z7.head
#print axioms Planar.Z7.head_add
#print axioms Planar.Z7.rep
#print axioms Planar.Z7.gapint
#print axioms Planar.Z7.gap_head
#print axioms Planar.Z7.gap_tail
#print axioms Planar.Z7.gap_start
#print axioms Planar.Z7.negpoint
#print axioms Planar.Z7.positive_head
#print axioms Planar.Z7.crossing
#print axioms Planar.Z7.base_dom
#print axioms Planar.Z7N.small_error
#print axioms Planar.Z7N.shape_error
#print axioms Planar.Z7N.edge
#print axioms Planar.Z7N.local_area
#print axioms Planar.Z7N.cdf_product
#print axioms Planar.Z7N.gamma_gap
#print axioms Planar.Z7N.gamma_kol
#print axioms Planar.Z7N.height_uniform
#print axioms Planar.Z7N.uniform
#print axioms Planar.Z7N.dimension_order
#print axioms Planar.Z7P.budget_eq
#print axioms Planar.Z7P.variance_eq
#print axioms Planar.Z7P.L_mem
#print axioms Planar.Z7P.L_int
#print axioms Planar.Z7P.M_mem
#print axioms Planar.Z7P.centered_bound
#print axioms Planar.Z7P.varL_int
#print axioms Planar.Z7P.varL_bounds
#print axioms Planar.Z7P.covL_major
#print axioms Planar.Z7P.covL_int
#print axioms Planar.Z7P.covL_bounds
#print axioms Planar.Z7N.Good.measurable
#print axioms Planar.Z7N.Good.prob
#print axioms Planar.Z7N.stream_at
#print axioms Planar.Z7N.initial_same
#print axioms Planar.Z7N.Good.cut_law
#print axioms Planar.Z7N.Good.append
#print axioms Planar.Z7N.Good.empty_initial
#print axioms Planar.Z7N.Good.past
#print axioms Planar.Z7N.Good.prefixes
#print axioms Planar.Z7N.Good.series
#print axioms Planar.Z7P.product_meas
#print axioms Planar.Z7P.product_nn
#print axioms Planar.Z7P.pull_density
#print axioms Planar.Z7P.product_law
#print axioms Planar.Z7P.curve_deriv
#print axioms Planar.Z7P.slope_deriv
#print axioms Planar.Z7P.curve_concave
#print axioms Planar.Z7P.init_meas
#print axioms Planar.Z7P.init_pos
#print axioms Planar.Z7P.init_nn
#print axioms Planar.Z7P.init_log
#print axioms Planar.Z7P.init_pull
#print axioms Planar.Z7P.first_push
#print axioms Planar.Z7P.energy_eq
#print axioms Planar.Z7P.perspective_le
#print axioms Planar.Z7P.perspective_anti
#print axioms Planar.Z7P.energy_le
#print axioms Planar.Z7P.score_mp
#print axioms Planar.Z7P.take_pos
#print axioms Planar.Z7P.score_mom
#print axioms Planar.Z7D.c_pos
#print axioms Planar.Z7D.normal_gap
#print axioms Planar.Z7D.weighted_cdf
#print axioms Planar.Z7D.lower_example
#print axioms Planar.Z7D.calibrate
#print axioms Planar.Z7D.large_floor
#print axioms Planar.Z7D.uniform_deficit
#print axioms Planar.Z7D.prescribed_deficit
#print axioms Planar.Z7.ramp_meas
#print axioms Planar.Z7.ramp_one
#print axioms Planar.Z7.ramp_flip
#print axioms Planar.Z7.ramp_int
#print axioms Planar.Z7.ramp_mul
#print axioms Planar.Z7.Pair.neg
#print axioms Planar.Z7.Pair.low
#print axioms Planar.Z7.Pair.high
#print axioms Planar.Z7.tail_integral
#print axioms Planar.Z7.survival_integral
#print axioms Planar.Z7.survival_integrable
#print axioms Planar.Z7.memoryless_interval
#print axioms Planar.Z7.denoise
#print axioms Planar.Z7P.skewFirst_pos
#print axioms Planar.Z7P.first_moments_exact
#print axioms Planar.Z7P.first_moments
#print axioms Planar.Z7P.lat_three
#print axioms Planar.Z7P.lat_moments
#print axioms Planar.Z7P.good_exists
#print axioms Planar.Z7P.Good.D_pos
#print axioms Planar.Z7P.Good.rad_pos
#print axioms Planar.Z7P.Good.rad_le
#print axioms Planar.Z7P.Good.rad_sq
#print axioms Planar.Z7P.Good.gam_le
#print axioms Planar.Z7P.Good.curvature
#print axioms Planar.Z7P.Good.wt_bound
#print axioms Planar.Z7P.Good.wt_lower
#print axioms Planar.Z7P.Good.wt_pos
#print axioms Planar.Z7P.Good.wt_le
#print axioms Planar.Z7P.Good.budget_bound
#print axioms Planar.Z7N.rad_pos
#print axioms Planar.Z7N.rad_zero
#print axioms Planar.Z7N.log_ratio
#print axioms Planar.Z7N.log_limit
#print axioms Planar.Z7N.mean_limit
#print axioms Planar.Z7N.latent_limit
#print axioms Planar.Z7N.sum_meas
#print axioms Planar.Z7N.limit_cdf
#print axioms Planar.Z7N.nongaussian
#print axioms Planar.Z7N.ends_strict
#print axioms Planar.Z7N.scale_sq
#print axioms Planar.Z7N.scale_top
#print axioms Planar.Z7N.past_limit
#print axioms Planar.Z7N.Good.endpoint
#print axioms Planar.Z7N.Good.decompose
#print axioms Planar.Z7N.msize_pos
#print axioms Planar.Z7N.msize_succ
#print axioms Planar.Z7N.msize_top
#print axioms Planar.Z7N.size_ratio
#print axioms Planar.Z7N.size_scale
#print axioms Planar.Z7P.dens_meas
#print axioms Planar.Z7P.move_meas
#print axioms Planar.Z7P.scale_lin
#print axioms Planar.Z7P.fiber
#print axioms Planar.Z7P.push
#print axioms Planar.Z7D.no_sublinear_replacement
#print axioms Planar.Z7.bias
#print axioms Planar.Z7.gamma_lift
#print axioms Planar.Z7.step_call
#print axioms Planar.Z7.ramp_step
#print axioms Planar.Z7.ramp_bias
#print axioms Planar.Z7.qmono
#print axioms Planar.Z7.contract
#print axioms Planar.Z7.momentsQ
#print axioms Planar.Z7.paired
#print axioms Planar.Z7N.mixture
#print axioms Planar.Z7N.coupled
#print axioms Planar.Z7N.var_ratio
#print axioms Planar.Z7N.cov_zero
#print axioms Planar.Z7N.budget_limit
#print axioms Planar.Z7N.residual_pos
#print axioms Planar.Z7N.shape_top
#print axioms Planar.Z7N.shape_scale
#print axioms Planar.Z7P.domain_convex
#print axioms Planar.Z7P.dens_nn
#print axioms Planar.Z7P.dens_pos
#print axioms Planar.Z7P.dens_log
#print axioms Planar.Z7P.shape
#print axioms Planar.Z7.Lpos
#print axioms Planar.Z7.normal
#print axioms Planar.Z7.root_le
#print axioms Planar.Z7.normal_step
#print axioms Planar.Z7.qapprox
#print axioms Planar.Z7N.normalized_limit
#print axioms Planar.Z7N.good_blocks
#print axioms Planar.Z7N.limiting_moments
#print axioms Planar.Z7N.skew_pos
#print axioms Planar.Z7N.target_not_normal
#print axioms Planar.Z7N.weak
#print axioms Planar.Z7N.failure
#print axioms Planar.Z7P.move_cert
#print axioms Planar.Z7P.part_cert
#print axioms Planar.Z7.price_formula
#print axioms Planar.Z7.price_bound
#print axioms Planar.Z7.bound_q
#print axioms Planar.Z7.bound_cdf
#print axioms Planar.Z7P.full_cert
#print axioms Planar.Z7.lifted_linear
#print axioms Planar.Z7.universal_pos
#print axioms Planar.Z7.scale_num
#print axioms Planar.Z7N.calibrated
#print axioms Planar.Z7N.exact_process
#print axioms Planar.Z7N.no_smaller_dimension
#print axioms Planar.Z7.linear
#print axioms Planar.Z7.linear_bound
#print axioms Planar.Z7D.usc_version
#print axioms Planar.Z7D.linear_raw
#print axioms Planar.Z7D.linear_marginal
