import Lean
import Parity16

/-! Optional diagnostic outside the parity proof. Follow the types and values
of project declarations reachable from the main result. Also check that
selected declarations from the earlier entry points are absent from the
environment. This supplements the clean build and statement audit. -/
open Lean

private partial def traceProof (env : Environment) (c : Name) : StateM NameSet Unit := do
  if (← get).contains c then return
  if !(c.toString.contains "Triangles16") then return
  modify fun s => s.insert c
  let walk (e : Expr) := e.getUsedConstants.forM (traceProof env)
  match env.checked.get.find? c with
  | some (.thmInfo v) => walk v.type *> walk v.value
  | some (.defnInfo v) => walk v.type *> walk v.value
  | some (.opaqueInfo v) => walk v.type *> walk v.value
  | some v => walk v.type
  | none => pure ()

run_cmd do
  let env ← getEnv
  let start := ``Triangles16.Parity.maximum_sixteen_unique
  let used := ((traceProof env start).run ({} : NameSet)).2
  let required := [``Triangles16.Parity.lower,
    ``Triangles16.Parity.Profiles.figure,
    ``Triangles16.Parity.Profiles.row_totals,
    ``Triangles16.Parity.Profiles.sum_degrees,
    ``Triangles16.Parity.reduce_to_lattice,
    ``Triangles16.Parity.integer_projection,
    ``Triangles16.Parity.avoid_by_powers,
    ``Triangles16.Parity.Power.avoid_roots,
    ``Triangles16.Parity.Power.read_coeff,
    ``Triangles16.Parity.score_projection,
    ``Triangles16.Parity.lift_diamond,
    ``Triangles16.Parity.lattice_case,
    ``Triangles16.Parity.normalize,
    ``Triangles16.Parity.primitive_case,
    ``Triangles16.Parity.primitive_split,
    ``Triangles16.Parity.part,
    ``Triangles16.Parity.contribution,
    ``Triangles16.Parity.free_bounds,
    ``Triangles16.Parity.score_add_X,
    ``Triangles16.Parity.X_sharp,
    ``Triangles16.Parity.selected_side,
    ``Triangles16.Parity.selected_gain,
    ``Triangles16.Parity.mixed_le_X,
    ``Triangles16.Parity.small,
    ``Triangles16.Parity.eight,
    ``Triangles16.Parity.support44,
    ``Triangles16.Parity.Square.nine,
    ``Triangles16.Parity.Square.coincide,
    ``Triangles16.Parity.eq3,
    ``Triangles16.Parity.eq5,
    ``Triangles16.Parity.omitted,
    ``Triangles16.Parity.three_thirteen,
    ``Triangles16.Parity.eq6_three,
    ``Triangles16.Parity.four_twelve,
    ``Triangles16.Parity.eq6_four,
    ``Triangles16.Parity.mixed_four,
    ``Triangles16.Parity.Star.full_rectangle,
    ``Triangles16.Parity.Star.matching_star,
    ``Triangles16.Parity.Star.spokes,
    ``Triangles16.Parity.five_union,
    ``Triangles16.Parity.six_union,
    ``Triangles16.Parity.exclude_twelve,
    ``Triangles16.Parity.M12_bound,
    ``Triangles16.Parity.N12_bound,
    ``Triangles16.Parity.N12_forced,
    ``Triangles16.Parity.N12_collinear,
    ``Triangles16.Parity.N12_tight,
    ``Triangles16.Parity.Overlap.M_translation,
    ``Triangles16.Parity.Overlap.N_translation,
    ``Triangles16.Parity.Overlap.change_one,
    ``Triangles16.Parity.Overlap.two_lines,
    ``Triangles16.Parity.Overlap.mult_spot,
    ``Triangles16.Parity.one_fifteen,
    ``Triangles16.Parity.close_seven,
    ``Triangles16.Parity.Midpoint.centre,
    ``Triangles16.Parity.Midpoint.pair_sum,
    ``Triangles16.Parity.Midpoint.three_pairs,
    ``Triangles16.Parity.Midpoint.leftover_unique,
    ``Triangles16.Parity.Midpoint.normalize_seven,
    ``Triangles16.Parity.Midpoint.normalize_eight,
    ``Triangles16.Hand.split_count,
    ``Triangles16.Hand.gain_cross,
    ``Triangles16.Hand.score_eq,
    ``Triangles16.Hand.mixed_le_square,
    ``Triangles16.Hand.mixed_loss,
    ``Triangles16.Hand.mixed_three,
    ``Triangles16.Hand.support22,
    ``Triangles16.Hand.support_three_three,
    ``Triangles16.Hand.support_three_four,
    ``Triangles16.Hand.support_three_five,
    ``Triangles16.Hand.bill_tight,
    ``Triangles16.Hand.tiny,
    ``Triangles16.Hand.five,
    ``Triangles16.Hand.six,
    ``Triangles16.Hand.seven_from,
    ``Triangles16.Hand.ninth,
    ``Triangles16.Hand.numeric,
    ``Triangles16.Hand.Midpoint.six_mates]
  for dep in required do
    unless used.contains dep do logError m!"Missing proof reference {dep}"
  logInfo m!"Checked {required.length} positive dependencies"
  let bypasses := [`Triangles16.Hand.Midpoint.centre, `Triangles16.Hand.Midpoint.finish,
    `Triangles16.Hand.close_seven, `Triangles16.Hand.support44, `Triangles16.Hand.W_score]
  for dep in bypasses do
    if used.contains dep then logError m!"Unexpected proof dependency {dep}"
  let absent := [`Triangles16.maximum_sixteen_unique, `Triangles16.Note.maximum_sixteen_unique,
    `Triangles16.Hand.maximum_sixteen_unique, `Triangles16.Hand.FirstRows.conclusion,
    `Triangles16.Hand.N12_tight, `Triangles16.Hand.M12_bound, `Triangles16.Hand.eight_from,
    `Triangles16.Note.Data.initial, `Triangles16.attainable_97, `Triangles16.triangles,
    `Triangles16.Cert.finalTable, `Triangles16.Cert.terminal_run]
  for dep in absent do
    if (env.find? dep).isSome then logError m!"Unexpected declaration {dep}"
  logInfo m!"Checked {bypasses.length} excluded references and {absent.length} absent declarations"
