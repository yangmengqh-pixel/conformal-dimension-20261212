# Errata and deviations

This comparison covers the original [12 December 2026 manuscript](../paper.pdf). Each entry records a grouped formalization choice. The statement of Theorem 1.1 has the same mathematical scope in Lean.

| Source | Asserted errata | Recorded deviations |
|---|---:|---:|
| 12 December 2026 manuscript | 0 | 3 |

## Errata

None asserted.

## Deviations

1. **Theorem 1.1, dimension type.** The formalization uses extended nonnegative reals for ordinary Hausdorff dimension and a real infimum for Ahlfors regular conformal dimension. The equality embeds the real infimum into the extended nonnegative reals. The theorem proves finiteness of the common value. See [ConformalHausdorffTarget](../AttainmentCarpet/ConformalHausdorffTarget.lean) and [Verify.lean](../Verify.lean).
2. **Lemma 4.1, finite covers.** The Lean estimate accepts finite collections of ancestor cells that cover every sufficiently fine generation. The proof uses a comparison generation deeper than every cover cell and counts each visited fine vertex once. The estimate applies to the finite cuts used in the theorem proof. See [CarpetGridCuts](../AttainmentCarpet/CarpetGridCuts.lean) and [MixedCoverCapacity](../AttainmentCarpet/MixedCoverCapacity.lean).
3. **Section 2 and Lemma 4.2, measure construction.** The manuscript describes pushing a consistent cylinder probability to the carpet. The formal proof builds a measure from weak limits of finite atomic measures. It proves a lower bound for each closed cell and an upper bound for open balls from the cylinders meeting the ball. These bounds handle points shared by multiple cells. See [AdditiveCellMasses](../AttainmentCarpet/AdditiveCellMasses.lean) and [CellMassBallBounds](../AttainmentCarpet/CellMassBallBounds.lean).

## Verification scope

The package proves Theorem 1.1 through the declarations in the [proof map](../README.md#proof-map). The expanded statement is checked from the public Lean import. An independent package review checked the source identities, statement scope, and dependency configuration.
