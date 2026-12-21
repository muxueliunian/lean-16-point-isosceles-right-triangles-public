# The parity proof in Lean 4

This guide accompanies the [`parity-r2` source snapshot](https://github.com/muxueliunian/lean-16-point-isosceles-right-triangles-public/tree/parity-r2) of *Isosceles right triangles on sixteen points*. The theorem and all required local imports are included. The formalization covers arbitrary real coordinates.

## Verification

The [toolchain](../lean-toolchain) specifies Lean 4.33.1 and the [Lake configuration](../lakefile.toml) requests Mathlib v4.33.1. Run commands from the repository root. The version label for this proof is `parity-r2`.

### Rebuild from source

The [rebuild script](../src/rebuild_parity.py) uses Python 3.10 or later and the standard library. It requires a matching Lean installation and compiled Mathlib dependencies. Its default package directory is `.lake/packages`. For a separate cache pass the parent directory containing `mathlib` and the other package folders.

```sh
python -B src/rebuild_parity.py --plan
python -B src/rebuild_parity.py --jobs 2
```

The plan checks the import closure without invoking Lean. The full command builds 17 modules under the new entry point, 47 supporting modules from `Hand16` and four shared modules from `Triangles16` in a fresh project object directory. It then runs the [statement audit](../src/VerifyParity16.lean). The 115 axiom reports must use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The script records the compilation and audit logs in a new directory under `build/`.

### Using Lake

For a new working copy with elan, the first two commands below resolve dependencies and fetch compiled Mathlib files. With dependencies already prepared, start at the build step. Specify the target explicitly, since the default target of this repository remains the earlier proof.

```sh
lake update
lake exe cache get
lake build Parity16
lake env lean src/VerifyParity16.lean
```

The isolated Python build and the Lake build are alternative routes. The local reproduction used prebuilt dependencies. A fresh download through Lake has not been checked end to end. The Python build writes to its own output directory. After a Lake build the following optional commands check particular dependencies and auxiliary statements.

```sh
lake env lean src/VerifyParityDeps.lean
lake env lean src/VerifyParityOrbits.lean
lake env lean src/VerifyParityDetails.lean
lake env lean src/VerifyParityCoset.lean
```

The [dependency diagnostic](../src/VerifyParityDeps.lean) checks selected references from the main theorem. The [stored bounds](../Hand16/Numbers.lean#L7) are upper estimates. The [displayed rows](../Parity16/Rows.lean#L106) and [recurrence](../Parity16/Rows.lean#L87) can be inspected separately.

## What the theorem says

Start with [the definitions in VerifyParity16](../src/VerifyParity16.lean#L9). A point is a pair of real numbers. The count filters unordered three-element subsets by squared side lengths $d,d,2d$ with $d>0$. A similarity is a bijection of the whole plane multiplying squared distances by one positive factor. Reflections are allowed.

[`VerifyParity16.result`](../src/VerifyParity16.lean#L63) gives a witness, the upper bound of 97, both directions of the equality criterion and a similarity between any two maximizers. This statement check uses the same proof as [`Triangles16.Parity.maximum_sixteen_unique`](../Parity16.lean#L35). Its key step is [`at_least`](../Parity16.lean#L17). Every sixteen-point set with **at least** 97 triangles is similar to $W$. Since $W$ has exactly 97, this also rules out larger counts.

## Where to find each argument

The section numbers follow the expanded R2 argument. Comments in some Lean files use the numbering of an earlier exposition. The links below identify related declarations, including supporting results proved outside the main theorem.

| Section | Mathematical question and Lean evidence |
| --- | --- |
| §1 | **Why can we pass to the lattice?** [`score_eq`](../Hand16/Score.lean#L74) identifies the directed count with the unordered count. [`figure`](../Parity16/Profiles.lean#L239) sums the rows of $W$. The [projection](../Parity16/Projection.lean#L57) preserves quarter-turns and [cannot decrease the count](../Parity16/Projection.lean#L79). [`lift_diamond`](../Parity16/Projection.lean#L203) needs injectivity on the [enlarged set](../Parity16/Projection.lean#L17) to recover the original configuration. |
| §2 | **Which centres may we choose?** [`normalize`](../Parity16/Gaussian.lean#L44) takes at least two lattice points to a primitive set. A [split](../Hand16/Colour.lean#L241) orders the two nonempty classes by size. [`X`](../Parity16/Centres.lean#L130) maximizes over at most $k$ positive positions. [`free_bounds`](../Parity16/Rows.lean#L45) requires $n\le15$ and $n+k\le16$. [`contribution`](../Parity16/Rows.lean#L52) treats the singleton separately and [`split_bound`](../Parity16/Rows.lean#L70) applies to the whole sixteen-point set. |
| §3 | **What limits the weights?** Use [`eq3`](../Parity16/Estimates.lean#L42), [`pair_deficit`](../Hand16/HitsRotate.lean#L85) and [`line_bound`](../Hand16/Grid.lean#L106). The rounded [`eq5`](../Parity16/Estimates.lean#L54) assumes $k\ge2$ and $v\le16$. The sharper estimates used here assume $v\ge7$ for [three centres](../Parity16/Estimates.lean#L61) and $v\ge6$ for [four](../Parity16/Estimates.lean#L67). The proof groups [one coset against all others](../Hand16/GridLattice.lean#L59) before the [matching argument](../Parity16/Star.lean#L145). |
| §4 | **How many positions occur?** The [sumsets](../Parity16/Sums.lean#L29) describe the numerators. Read the [two-pair bound](../Hand16/Hits22.lean#L141), the [three-point bounds](../Hand16/Support.lean#L160) and the [four-by-four bound](../Parity16/Square.lean#L199). The last needs disjoint parts and a square on one side. [`omitted`](../Parity16/Estimates.lean#L73) converts support size into lost weight. |
| §5 | **How do ties enter?** [`Profiles.all`](../Parity16/Profiles.lean#L147) checks the eleven fixed profiles. [`cutoff`](../Parity16/Estimates.lean#L26) orders selected and omitted weights. At equality in the bound for an actual opposite class, [`bill_tight`](../Hand16/Profile.lean#L109) forces all positions strictly above a positive cutoff and allows only positions at or above it. Positions here use doubled coordinates. |
| §6 | **Which small sets can attain equality?** Follow [`tiny`](../Hand16/Tiny.lean#L60), [`five`](../Hand16/Five.lean#L46) and [`six`](../Hand16/Six.lean#L52). The [free-centre implications](../Parity16/Details.lean#L89) include the thresholds 18 at $(5,7)$ and 26 at $(6,6)$, forcing $P_5$ and $P_6$. |
| §7 | **Where does geometry improve a numerical bound?** [`seven_eight_from`](../Hand16/Seven.lean#L83) forces $P_7$ at 37. The [balanced eight-point case](../Parity16/Eight.lean#L25) uses the ten-position estimate at 17 or 18 internal triangles. The [nine-point proof](../Hand16/Nine.lean#L44) isolates $4+5$ at 27 or more. |
| §8 | **Why does the recurrence leave 98?** [`last_columns`](../Parity16/Rows.lean#L93) gives all eight preliminary bounds. [`last_split`](../Hand16/Numbers.lean#L50) leaves three possibilities at 97. [`three_thirteen`](../Parity16/Closing.lean#L49) reduces the thirteen-point contribution to at most 91. |
| §9 | **Why does $4+12$ fail?** [`four_twelve`](../Parity16/Closing.lean#L68) forces $M$ or $N$. [`M12_bound`](../Parity16/Overlap.lean#L258) gives 82 even with a tie at fourth place. For $N$ the [upper bound is 85](../Parity16/Overlap.lean#L267). At equality, [three centres are collinear](../Parity16/Overlap.lean#L354), and the [nonsquare bound](../Hand16/Tiny.lean#L23) for the other part is ten. |
| §10 | **What fixes the last configuration?** [`one_fifteen`](../Parity16/Closing.lean#L98) forces fourteen hits at the singleton. [`three_pairs`](../Parity16/Midpoint.lean#L48) uses $m=2c$ and derives $3m+p=(2,0)$. [`leftover_unique`](../Parity16/Midpoint.lean#L67) fixes $p$ and $m$. In the final coordinate check the centre is for all fifteen points, so multiplication by $1+i$ takes $c=1/2$ to the allowed translate from §2. [`finish`](../Parity16/Midpoint.lean#L149) identifies the resulting set with $W$. |

Three supplements import `Parity16`. The main theorem has no dependency on those files.

- The orbit checks cover [three hits on four points](../src/VerifyParityOrbits.lean#L25) and [at most five hits on six](../src/VerifyParityOrbits.lean#L133).
- The lattice checks include [generation by differences and their turns](../src/VerifyParityDetails.lean#L12) and the [odd-size single-centre bound](../src/VerifyParityDetails.lean#L71).
- [Zero-weight padding](../src/VerifyParityCoset.lean#L70) gives exactly $k$ positions in the prescribed translate for opposite lattice colours.

## Scope

The statement audit uses the same upper-bound proof. A successful kernel check establishes the formal statements. The correspondence to the mathematical exposition remains open to review. AI tools assisted with the argument, formalization and writing.
